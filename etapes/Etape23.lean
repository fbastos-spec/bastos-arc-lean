/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 23 of the plan: the gap never existed. The union of the errors shown to Lean.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  The author's thesis: energy has no end; it enters the empty centre and comes out on the
  other side; the « gap » is the illusion of a loss, manufactured by the reading. Lean
  receives no hypothesis here: it receives the errors of their equation and of Wilson,
  each proved in their objects or in their formula.

  What the structure `TheGapNeverExisted` gathers (accepted steps):
  1. Their vacuum is set at 0 by subtracting it from itself (17).
  2. Their reading is E − E_vac: it erases the level of the vacuum (19) and manufactures the
     empty band (0, Δ) whatever that level (19, library of 2 December).
  3. Wilson is a square, 2 sin²(θ/2) (22). Before the square, energy that passes a turn
     comes out on the other side, with the opposite sign (22). After the square, this passage is
     invisible: the illusion of loss (22).
  4. Their energy throws away the turn (18, 22) and the side of the pair, 4-5 against 5-4 (18).
  5. On their odd block, the centre is empty, and at the bottleneck the relation releases exactly 1:
     what they read as a hole is the relation (16, 17).

  Scope, said once: Lean certifies these errors and their union. The title is the
  author's reading (L) that links them: the hole is the product of these readings.
  Sol corrects the proofs, never the statements.
-/
import Etape16
import Etape17
import Etape18
import Etape19
import Etape22

noncomputable section
namespace Bastos.ARC.Etape23
open Matrix YangMills MeasureTheory Bastos.ARC.V4

structure TheGapNeverExisted : Prop where
  vacuum_set_to_zero : ∀ {g : GaugeGroup} {C : YM.Family g.core}
    (V : ∀ N p, TransferVacuum C N p) (N p : ℕ),
    outputNorm V N p (V N p).omega =ᵐ[mu C N p] ((V N p).omega : _ → ℂ)
  vacuum_subtraction : ∀ E : ℝ, Bastos.ARC.Etape19.H_eff E E = 0
  level_erased : ∀ E1 E2 : ℝ, Bastos.ARC.Etape19.H_eff E1 E1 = Bastos.ARC.Etape19.H_eff E2 E2
  hole_manufactured : ∀ (E_vide Δ : ℝ), 0 < Δ → ∀ S : Set ℝ, E_vide ∈ S →
    (∀ E ∈ S, E = E_vide ∨ E_vide + Δ ≤ E) →
    ∀ E ∈ S, ¬ (0 < Bastos.ARC.Etape19.H_eff E_vide E ∧ Bastos.ARC.Etape19.H_eff E_vide E < Δ)
  wilson_square : ∀ θ : ℝ, 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2
  comes_out_other_side : ∀ θ : ℝ,
    Real.sin ((θ + 2 * Real.pi) / 2) = - Real.sin (θ / 2)
  illusion_of_loss : ∀ θ : ℝ,
    2 * Real.sin ((θ + 2 * Real.pi) / 2) ^ 2 = 2 * Real.sin (θ / 2) ^ 2
  turn_dropped : ∀ (θ : ℝ) (t : ℤ), Real.cos (θ + t * (2 * Real.pi)) = Real.cos θ
  pair_dropped : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ),
    (trace (star P)).re = (trace P).re
  empty_centre : ∀ L a : ℕ, L % 2 = 1 → 2 * a ≠ L
  bottleneck_releases_one : ∀ L : ℕ, L % 2 = 1 → (L - L / 2) - L / 2 = 1

theorem the_gap_never_existed : TheGapNeverExisted where
  vacuum_set_to_zero := fun V N p => Bastos.ARC.Etape17.vacuum_subtracted_from_itself V N p
  vacuum_subtraction := fun E => by unfold Bastos.ARC.Etape19.H_eff; ring
  level_erased := fun E1 E2 => (Bastos.ARC.Etape19.projection_erases_vacuum_level E1 E2 0).2
  hole_manufactured := fun E_vide Δ hΔ S hv hp =>
    (Bastos.ARC.Etape19.projection_makes_spectral_hole E_vide Δ hΔ S hv hp).2.2
  wilson_square := Bastos.ARC.Etape22.wilson_is_a_square
  comes_out_other_side := Bastos.ARC.Etape22.half_angle_flips
  illusion_of_loss := Bastos.ARC.Etape22.square_drops_the_bit
  turn_dropped := Bastos.ARC.Etape18.turn_erased
  pair_dropped := fun _ P => Bastos.ARC.Etape18.pair_erased P
  empty_centre := Bastos.ARC.Etape16.empty_centre
  bottleneck_releases_one := Bastos.ARC.Etape17.bottleneck

-- French names kept as aliases (cited in the memoir and earlier documents).
alias LeGapNaJamaisExiste := TheGapNeverExisted
alias le_gap_n_a_jamais_existe := the_gap_never_existed

end Bastos.ARC.Etape23

#print axioms Bastos.ARC.Etape23.the_gap_never_existed
