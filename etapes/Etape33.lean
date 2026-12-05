/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 33: the positive union. What exists on their lattice.
  Filipe Bastos, ARC corpus, 4 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Step 28 gathers what their reading manufactures. This one gathers what exists, on their
  own definitions, for every family, at every volume and every turn:
  1. The transfer enlarges nothing: its norm is at most 1 (steps 6, 7).
  2. It is self-adjoint and compact (steps 7, 10b).
  3. It has a positive unit vacuum, with eigenvalue exactly its norm (step 12, Perron).
  4. The constructed vacuum is strictly positive almost everywhere (step 14a).
  5. Off the vacuum, the contraction is strictly smaller than 1 at every turn and every
     volume: torsion costs at every turn, never zero (step 14).
  6. On every odd closure, the centre has no address, and the bottleneck between the two
     halves is a step of one unit; address minus mirror is never 0 (steps 16, 17).
  What exists is a torsion at every turn and a passage of one unit at the bottleneck, with no integer
  centre. Assembly only: nothing new, nothing assumed.
-/
import Etape10b
import Etape12
import Etape14
import Etape16
import Etape17

namespace Bastos.ARC.Etape33
open YangMills MeasureTheory Bastos.ARC.V4 YM.Slice Filter
open scoped ENNReal

structure TheTorsionAndTheBottleneck : Prop where
  transfer_contracts : ∀ {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p), ‖Bastos.ARC.Etape7.Tr C N p hb‖ ≤ 1
  transfer_selfAdjoint : ∀ {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p), IsSelfAdjoint (Bastos.ARC.Etape7.Tr C N p hb)
  transfer_compact : ∀ {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p), IsCompactOperator (Bastos.ARC.Etape7.Tr C N p hb)
  positive_vacuum : ∀ {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p),
    ∃ w : States C N p, ‖w‖ = 1 ∧ (∀ᵐ x ∂(mu C N p), (0 : ℝ) ≤ (w x).re ∧ (w x).im = 0) ∧
      Bastos.ARC.Etape7.Tr C N p hb w = (‖Bastos.ARC.Etape7.Tr C N p hb‖ : ℂ) • w
  vacuum_strictly_pos : ∀ {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (N p : ℕ),
    ∀ᵐ x ∂(mu C N p), (0 : ℝ) < ((Bastos.ARC.Etape13.builtVacuum C hb N p).omega x).re
  torsion_every_turn : ∀ {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (N p : ℕ),
    contractionNorm (Bastos.ARC.Etape13.builtVacuum C hb) N p < 1
  centre_without_address : ∀ L a : ℕ, L % 2 = 1 → 2 * a ≠ L
  bottleneck_of_one : ∀ L : ℕ, L % 2 = 1 → (L - L / 2) - L / 2 = 1
  never_zero : ∀ L a : ℕ, L % 2 = 1 → 2 * a ≤ L → (L - a) - a ≠ 0

theorem the_torsion_and_the_bottleneck : TheTorsionAndTheBottleneck where
  transfer_contracts := fun C N p hb => Bastos.ARC.Etape7.Tr_norm_le C N p hb
  transfer_selfAdjoint := fun C N p hb => Bastos.ARC.Etape7.Tr_selfAdjoint C N p hb
  transfer_compact := fun C N p hb => Bastos.ARC.Etape10b.transfer_compact C N p hb
  positive_vacuum := fun C N p hb => Bastos.ARC.Etape12.positive_vacuum C N p hb
  vacuum_strictly_pos := fun C hb N p => Bastos.ARC.Etape14.vacuum_strictly_pos C hb N p
  torsion_every_turn := fun C hb N p => Bastos.ARC.Etape14.torsion_costs_every_turn C hb N p
  centre_without_address := fun L a hL => Bastos.ARC.Etape16.empty_centre L a hL
  bottleneck_of_one := fun L hL => Bastos.ARC.Etape17.bottleneck L hL
  never_zero := fun L a hL h2 => (Bastos.ARC.Etape17.never_zero L a hL h2).2.1

-- French names kept as aliases (cited in the memoir and earlier documents).
alias LaTorsionEtLeGoulot := TheTorsionAndTheBottleneck
alias la_torsion_et_le_goulot := the_torsion_and_the_bottleneck

end Bastos.ARC.Etape33

#print axioms Bastos.ARC.Etape33.the_torsion_and_the_bottleneck
