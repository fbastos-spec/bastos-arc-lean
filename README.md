# Bastos.ARC · Yang–Mills, Torsion and the Gap

[![Lean verification](https://github.com/fbastos-spec/bastos-arc-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/fbastos-spec/bastos-arc-lean/actions/workflows/verify.yml)

**Filipe Bastos** · ARC, Architecture of Relational Coherence · [bastosfilipe.com](https://bastosfilipe.com) · ORCID [0009-0003-6671-1323](https://orcid.org/0009-0003-6671-1323) · CC BY 4.0

Lean 4 proofs written on the very definitions of the public repository
[`yang-mills-group/OpenAI-YM-20261028`](https://github.com/yang-mills-group/OpenAI-YM-20261028)
(revision `3456e5e`), Lean 4.32.0, Mathlib `81a5d257`. Every declaration lives under the namespace
`Bastos.ARC`. No `sorry`; the only axioms are `propext`, `Classical.choice` and `Quot.sound`,
checked for every declaration listed in `controle_noms.txt`.

```lean
#eval Bastos.ARC.signature
-- "Filipe Bastos · ARC, Architecture of Relational Coherence · https://bastosfilipe.com · ORCID 0009-0003-6671-1323 · CC BY 4.0"
```

## Thesis

The gap never existed. It is neither proved nor refuted inside the received framework: that framework
manufactures it. The steps show, on the repository's own definitions, where it is made:

- **Step 0** · The founding figure: two circles and a square; the Wilson profile is ½ of a squared oriented chord; Tsirelson's 2√2 without Hilbert space, attained on the square's diagonals  
  `Bastos.ARC.FigureFondamentale.tsirelson_without_hilbert`
- **Step 14** · Strict contraction off the vacuum at fixed indices: torsion costs at each turn  
  `Bastos.ARC.Etape14.torsion_costs_every_turn`
- **Step 22, 27** · The Wilson energy is a square: it discards the turn and the sign; every value has infinitely many lifted angles  
  `wilson_is_a_square`, `infinite_fibre_wilson`
- **Step 25, 26** · 9 written as 0 seats the fixed point of the site mirror on an address; the repository's own link cut has none  
  `nine_written_zero`, `link_junction`
- **Step 28** · Assembly of the contradictions (seven fields)  
  `Bastos.ARC.Etape28.the_gap_never_existed`
- **Step 30** · `Gap T` is, word for word, a band read from the fixed point of the site mirror  
  `gap_read_from_seat`
- **Step 31** · Under W0–W2 the whole vacuum spectral measure sits at that point: μ_Ω = δ₀  
  `vacuum_measure_eq_dirac`
- **Step 32** · The spectral measure is a square that discards the global phase; the band reads only the time axis; on the ring of nine, the ninth harmonic is motionless  
  `phase_erased`, `band_reads_only_time`
- **Step 33** · What exists on their lattice: the transfer contracts, is self-adjoint and compact, has a strictly positive vacuum, torsion costs at every turn, and the bottleneck passes by one unit  
  `Bastos.ARC.Etape33.the_torsion_and_the_bottleneck`

The memoir that goes with these files:
[English PDF](https://bastosfilipe.com/arc/dossiers/Yang_Mills_torsion_and_the_gap_v1_0_en.pdf) ·
[PDF français](https://bastosfilipe.com/arc/dossiers/Yang_Mills_la_torsion_et_le_gap_v1_0_fr.pdf) ·
[online reading](https://bastosfilipe.com/arc/dossiers/lire/Yang_Mills_torsion_and_the_gap_v1_0/).

## Reproduce

```sh
git clone https://github.com/yang-mills-group/OpenAI-YM-20261028.git
cd OpenAI-YM-20261028
git checkout --detach 3456e5e75cf8d4cd558955a5c7638fba2d68f464
lake exe cache get
python3 /path/to/bastos-arc-lean/verifier.py . --preparer
```

The script compiles every module in a fresh directory, then asks Lean for the axioms of each declaration in
`controle_noms.txt` and rejects anything beyond the three standard axioms. The same check runs on every push
(GitHub Actions).

## Layout

- `etapes/` steps 0 to 19 and 22 to 33 (step 10 in two files)
- `appui/` supporting modules and the signature `BastosARC.lean`
- `complements/` bottleneck quantifiers, kernel rate, Wilson values in SU(3)
- `journaux_edition1/` logs of edition 1 (namespace `ARC`, compiled 3 December 2026)
- `LISEZ_MOI.md` the same notice in French

Ideas, thesis and readings: Filipe Bastos. Lean formalisation and checks: with Claude (Anthropic) and OpenAI Codex.
Lean identifiers and comments are in English (seat, bottleneck, the gap never existed). The original French names remain available as aliases (`alias le_gap_n_a_jamais_existe := the_gap_never_existed`), so every name cited in the memoir still compiles. File and namespace names are unchanged.
