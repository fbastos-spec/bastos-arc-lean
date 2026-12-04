# Bastos.ARC · Yang–Mills, la torsion et le gap · dossier Lean

Filipe Bastos · ARC, Architecture de la Cohérence Relationnelle · https://bastosfilipe.com · CC BY 4.0
Édition 2, 3 décembre 2026. Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

## La marque

Tous les théorèmes de cette édition sont rangés sous l'espace de noms `Bastos.ARC`
(par exemple `Bastos.ARC.Etape28.le_gap_n_a_jamais_existe`,
`Bastos.ARC.Etape30.gap_lu_depuis_le_siege`, `Bastos.ARC.FigureFondamentale.tsirelson_sans_hilbert`).
Chaque fichier porte en tête : Copyright (c) 2026 Filipe Bastos, CC BY 4.0, Authors: Filipe Bastos.
Le module `appui/BastosARC.lean` porte la signature, lisible dans Lean :

    #eval Bastos.ARC.signature
    -- "Filipe Bastos · ARC, Architecture de la Cohérence Relationnelle · https://bastosfilipe.com · CC BY 4.0"

Les modules d'appui `YangMills.ARC.Direct` et `YangMills.ARC.SansReseau` gardent leur nom, parce qu'ils
reprennent la cible du dépôt `yang-mills-group/OpenAI-YM-20261028`.

## Contenu

- `etapes/` : étapes 0 à 19 et 22 à 32 (deux fichiers pour l'étape 10). L'étape 0 est la Figure
  fondamentale : deux cercles, le carré, le pli 1/2, le pont vers Wilson (1 − cos θ = ½ × corde²),
  la borne séparable 2 et le plafond de Tsirelson 2√2 sans espace de Hilbert, atteint sur les diagonales du carré.
- `appui/` : huit modules d'appui et la signature `BastosARC.lean`.
- `complements/` : quantificateurs du goulot, taux du noyau, valeurs de Wilson dans SU(3).
- `controle_noms.txt` : les 132 déclarations dont `verifier.py` contrôle les axiomes.
- `journaux_edition1/` : journaux de l'édition 1 (espace de noms `ARC`, compilée le 3 décembre 2026,
  axiomes standard seuls). Les journaux de l'édition 2 sont écrits par `verifier.py` à la recompilation.

## Recompiler

Lean et Lake 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997, dépôt à la révision
3456e5e75cf8d4cd558955a5c7638fba2d68f464 :

    git clone https://github.com/yang-mills-group/OpenAI-YM-20261028.git
    cd OpenAI-YM-20261028
    git checkout --detach 3456e5e75cf8d4cd558955a5c7638fba2d68f464
    lake exe cache get
    python3 /chemin/vers/ce/dossier/verifier.py . --preparer

Le script compile tous les modules dans un répertoire neuf, puis interroge Lean sur les déclarations de
`controle_noms.txt` et refuse tout axiome autre que `propext`, `Classical.choice` et `Quot.sound`.

`SHA256SUMS` contient les empreintes de tous les autres fichiers.
