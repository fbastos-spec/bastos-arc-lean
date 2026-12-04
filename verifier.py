#!/usr/bin/env python3
"""Recompile les sources ARC avec les dépendances externes du dépôt épinglé."""
import argparse
import graphlib
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess
import tempfile

racine = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("depot", type=Path)
cli.add_argument("--preparer", action="store_true", help="construire au préalable les modules externes avec Lake")
cli.add_argument("--sortie", type=Path, help="dossier neuf où écrire objets et journaux")
cli.add_argument("--jobs", type=int, default=2, choices=range(1, 9), help="nombre de compilations simultanées")
args = cli.parse_args()
repo = args.depot.resolve()

def commande(*argv):
    return subprocess.check_output(argv, cwd=repo, text=True).strip()

if commande("git", "rev-parse", "HEAD") != "3456e5e75cf8d4cd558955a5c7638fba2d68f464":
    raise SystemExit("Révision du dépôt différente de celle du mémoire.")
if not commande("lake", "env", "lean", "--version").startswith("Lean (version 4.32.0,"):
    raise SystemExit("Lean 4.32.0 requis.")
if not commande("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD").startswith("81a5d257"):
    raise SystemExit("Révision Mathlib différente de celle du mémoire.")

dossiers = ["appui", "etapes", "complements"]
sources = {f.stem: f for d in dossiers for f in (racine/d).glob("*.lean")}
imports = {n: re.findall(r"^import\s+([A-Za-z0-9_.]+)", f.read_text(), re.M) for n,f in sources.items()}
externes = sorted({i for lst in imports.values() for i in lst if i not in sources})
if args.preparer:
    subprocess.run(["lake", "build", *("+"+i for i in externes)], cwd=repo, check=True)

out = args.sortie.resolve() if args.sortie else Path(tempfile.mkdtemp(prefix="arc-lean-"))
if args.sortie:
    out.mkdir(parents=True, exist_ok=False)
print("Résultats :", out, flush=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(out) + os.pathsep + commande("lake", "env", "printenv", "LEAN_PATH")
lean = commande("lake", "env", "which", "lean")
fini = set()

def compiler(n):
    fichier = sources[n]
    print(n, flush=True)
    proc = subprocess.run([lean, "--root="+str(fichier.parent), "-o", str(out/(n+".olean")), str(fichier)],
                          cwd=repo, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out/(n+".log")).write_text(proc.stdout)
    if proc.returncode:
        raise SystemExit(proc.stdout or f"Échec : {n}")
graph = graphlib.TopologicalSorter({n: [d for d in imports[n] if d in sources] for n in sources})
graph.prepare()
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    actifs = {}
    while graph.is_active():
        for n in graph.get_ready():
            actifs[pool.submit(compiler, n)] = n
        for future in wait(actifs, return_when=FIRST_COMPLETED).done:
            n = actifs.pop(future)
            future.result()
            graph.done(n)
            fini.add(n)
print(f"{len(fini)} modules compilés.", flush=True)

noms = [l.strip() for l in (racine/"controle_noms.txt").read_text().splitlines() if l.strip()]
if len(set(noms)) != len(noms) or len(noms) < 115:
    raise SystemExit("Liste de contrôle incomplète.")
requete = out/"Controle.lean"
requete.write_text("".join(f"import {n}\n" for n in sorted(sources))
                   + "".join(f"#print axioms {n}\n" for n in noms))
proc = subprocess.run([lean, str(requete)], cwd=repo, env=env, text=True,
                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
(out/"Controle.log").write_text(proc.stdout)
if proc.returncode:
    raise SystemExit(proc.stdout)
resultats = {}
texte = " ".join(proc.stdout.split())  # Lean coupe les longues lignes : on les recolle
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", texte):
    resultats[m[1]] = {a.strip() for a in m[2].split(",") if a.strip()}
for m in re.finditer(r"'([^']+)' does not depend on any axioms", texte):
    resultats[m[1]] = set()
if set(resultats) != set(noms):
    manquants = sorted(set(noms) - set(resultats))
    raise SystemExit("Contrôle incomplet. Noms sans réponse : " + ", ".join(manquants)
                     + "\n" + proc.stdout[-4000:])
autorises = {"propext", "Classical.choice", "Quot.sound"}
for nom, axiomes in resultats.items():
    if axiomes - autorises:
        raise SystemExit(f"{nom} utilise des axiomes supplémentaires : {axiomes - autorises}")
print(f"{len(resultats)} déclarations contrôlées.")
