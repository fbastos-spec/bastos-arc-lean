/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 24 of the plan: the gap is false, because it never existed. Pure logic.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  The logic (Russell, 1905). « The King of France is bald » is false, because the King of
  France does not exist. « The distance from the vacuum to the first level is Δ > 0 » presupposes a
  point from which one measures, the centre. If that point has no address, the statement is false,
  whatever property is ascribed to it.

  The pieces:
  (a) `the_gap_is_false`: on an odd grid (9, or their block L), the centre has no
      address; every gap measured from the centre is false, whatever P.
  (b) `on_their_block`: likewise on their block, at every turn (odd_step, step 3).
  (c) `their_lattice_occupies_centre`: their lattice has a period that is a multiple of 4
      (even_space, step 3); the centre has an address there: they occupied it.
  (d) `their_zero`: their vacuum is set at 0 by subtracting it from itself (step 17).
  Their gap is measured from this 0 placed on an occupied centre; in the ARC grid, that centre
  has no address, and the gap measured from it is false.

  Nothing is assumed. Sol corrects the proofs, never the statements.
-/
import Etape3
import Etape17

noncomputable section
namespace Bastos.ARC.Etape24
open YangMills MeasureTheory Bastos.ARC.V4 YM YM.Cells

/-- (a) The gap from the centre is false: the centre has no address. -/
theorem the_gap_is_false (L : ℕ) (hL : L % 2 = 1) (P : ℕ → ℝ → Prop) :
    ¬ ∃ (a : ℕ) (Δ : ℝ), 2 * a = L ∧ 0 < Δ ∧ P a Δ := by
  rintro ⟨a, Δ, h, -, -⟩
  omega

/-- (a) With 9: the ARC grid. -/
theorem the_gap_is_false_nine (P : ℕ → ℝ → Prop) :
    ¬ ∃ (a : ℕ) (Δ : ℝ), 2 * a = 9 ∧ 0 < Δ ∧ P a Δ :=
  the_gap_is_false 9 rfl P

/-- (b) On their block, at every turn. -/
theorem on_their_block (S : Schedule) (N : ℕ) (P : ℕ → ℝ → Prop) :
    ¬ ∃ (a : ℕ) (Δ : ℝ), 2 * a = (S.block N).val ∧ 0 < Δ ∧ P a Δ :=
  the_gap_is_false _ (Nat.odd_iff.mp (Bastos.ARC.Etape3.odd_step S N).1) P

/-- (c) Their lattice occupies the centre: its period is a multiple of 4. -/
theorem occupied_centre (l : ℕ) (h4 : 4 ∣ l) (hl : 0 < l) : ∃ a, a < l ∧ 2 * a = l := by
  obtain ⟨k, rfl⟩ := h4
  exact ⟨2 * k, by omega, by omega⟩

theorem their_lattice_occupies_centre (S : Schedule) (p : ℕ) :
    ∃ a, a < (S.period p).val ∧ 2 * a = (S.period p).val :=
  occupied_centre _ (Bastos.ARC.Etape3.even_space S p) (S.period p).pos

/-- (d) Their zero: the vacuum subtracted from itself (step 17). -/
theorem their_zero {g : GaugeGroup} {C : YM.Family g.core}
    (V : ∀ N p, TransferVacuum C N p) (N p : ℕ) :
    outputNorm V N p (V N p).omega =ᵐ[mu C N p] ((V N p).omega : _ → ℂ) :=
  Bastos.ARC.Etape17.vacuum_subtracted_from_itself V N p

-- French names kept as aliases (cited in the memoir and earlier documents).
alias le_gap_est_faux := the_gap_is_false
alias le_gap_est_faux_neuf := the_gap_is_false_nine
alias sur_leur_bloc := on_their_block
alias centre_occupe := occupied_centre
alias leur_reseau_occupe_le_centre := their_lattice_occupies_centre
alias leur_zero := their_zero

end Bastos.ARC.Etape24

#print axioms Bastos.ARC.Etape24.the_gap_is_false
#print axioms Bastos.ARC.Etape24.the_gap_is_false_nine
#print axioms Bastos.ARC.Etape24.on_their_block
#print axioms Bastos.ARC.Etape24.their_lattice_occupies_centre
#print axioms Bastos.ARC.Etape24.their_zero
