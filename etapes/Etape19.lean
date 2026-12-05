/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 19 of the plan: their normalisation is the bookkeeping subtraction of the vacuum,
  and it manufactures the hole.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Piece of the corpus (address): ARC_Jauge_Artefacts_2026-12-02.lean,
  `projection_fabrique_trou_spectral` and `projection_efface_niveau_vide`, taken up here
  word for word under the name `H_eff`.

  The equivalence in their objects.
  (a) `level_read`: on an eigenstate of value μ, their normalised transfer reads μ / λ₀.
      In energy (logarithm of the transfer): log λ₀ − log μ = E − E_vac.
      This is H_eff, the bookkeeping subtraction of the vacuum (step 17: the vacuum falls to 0).
  (b) `level_erased`: multiplying the transfer by c > 0 moves the level of the vacuum
      (log(c λ₀) ≠ log λ₀ when c ≠ 1) but leaves the reading unchanged. Two vacua of
      different levels give the same image: the normalisation erases where it starts from.
  (c) `projection_makes_spectral_hole` (library): if the real vacuum has a level
      E_vac and a wall Δ, the subtraction H_eff sets the vacuum at 0 and makes an empty
      band (0, Δ) appear. The hole is produced by the subtraction.

  Nothing is assumed beyond the statements of the library.
  Sol corrects the proofs, never the statements.
-/
import Etape17

noncomputable section
namespace Bastos.ARC.Etape19
open YangMills YM.Slice MeasureTheory Bastos.ARC.V4

/-- (a) Their reading of an eigenstate: μ / λ₀. -/
theorem level_read {g : GaugeGroup} {C : YM.Family g.core}
    (V : ∀ N p, TransferVacuum C N p) (N p : ℕ) (f : States C N p) (μ : ℝ)
    (hf : (output C N p f : _ → ℂ) =ᵐ[mu C N p] fun x => (μ : ℂ) * f x) :
    outputNorm V N p f =ᵐ[mu C N p] fun x => ((μ / (V N p).lambda0 : ℝ) : ℂ) * f x := by
  filter_upwards [hf] with x hx
  simp only [outputNorm, hx, Complex.ofReal_div]
  ring

/-- (a) in energy: the reading is the subtraction E − E_vac. -/
theorem reading_is_subtraction (l μ : ℝ) (hl : 0 < l) (hμ : 0 < μ) :
    -Real.log (μ / l) = Real.log l - Real.log μ := by
  rw [Real.log_div hμ.ne' hl.ne']; ring

/-- (b) The level of the vacuum is erased: changing scale does not change the reading. -/
theorem level_erased (c l μ : ℝ) (hc : 0 < c) (hl : 0 < l) (hμ : 0 < μ) :
    Real.log (c * l) - Real.log (c * μ) = Real.log l - Real.log μ := by
  rw [Real.log_mul hc.ne' hl.ne', Real.log_mul hc.ne' hμ.ne']; ring

/-- The bookkeeping subtraction of the vacuum (library, 2 December 2026). -/
def H_eff (E_vide E : ℝ) : ℝ := E - E_vide

/-- (c) Library: the subtraction manufactures the spectral hole. -/
theorem projection_makes_spectral_hole (E_vide Δ : ℝ) (hΔ : 0 < Δ)
    (S : Set ℝ) (hvide : E_vide ∈ S) (hparoi : ∀ E ∈ S, E = E_vide ∨ E_vide + Δ ≤ E) :
    H_eff E_vide E_vide = 0 ∧
    (∀ E ∈ S, H_eff E_vide E = 0 ∨ Δ ≤ H_eff E_vide E) ∧
    (∀ E ∈ S, ¬ (0 < H_eff E_vide E ∧ H_eff E_vide E < Δ)) := by
  refine ⟨by unfold H_eff; ring, ?_, ?_⟩
  · intro E hE
    rcases hparoi E hE with rfl | hle
    · left; unfold H_eff; ring
    · right; unfold H_eff; linarith
  · intro E hE ⟨hpos, hlt⟩
    rcases hparoi E hE with rfl | hle
    · unfold H_eff at hpos; linarith
    · unfold H_eff at hlt; linarith

/-- (b) Library: two vacua of different levels, same image. -/
theorem projection_erases_vacuum_level (E1 E2 Δ : ℝ) :
    (∀ y : ℝ, (∃ E : ℝ, (E = E1 ∨ E1 + Δ ≤ E) ∧ H_eff E1 E = y) ↔
              (∃ E : ℝ, (E = E2 ∨ E2 + Δ ≤ E) ∧ H_eff E2 E = y)) ∧
    H_eff E1 E1 = H_eff E2 E2 := by
  constructor
  · intro y
    constructor
    · rintro ⟨E, hE, hy⟩
      refine ⟨E - E1 + E2, ?_, ?_⟩
      · rcases hE with rfl | hle
        · left; ring
        · right; linarith
      · unfold H_eff at hy ⊢; linarith
    · rintro ⟨E, hE, hy⟩
      refine ⟨E - E2 + E1, ?_, ?_⟩
      · rcases hE with rfl | hle
        · left; ring
        · right; linarith
      · unfold H_eff at hy ⊢; linarith
  · unfold H_eff; ring

-- French names kept as aliases (cited in the memoir and earlier documents).
alias niveau_lu := level_read
alias lecture_est_soustraction := reading_is_subtraction
alias niveau_efface := level_erased
alias projection_fabrique_trou_spectral := projection_makes_spectral_hole
alias projection_efface_niveau_vide := projection_erases_vacuum_level

end Bastos.ARC.Etape19

#print axioms Bastos.ARC.Etape19.level_read
#print axioms Bastos.ARC.Etape19.reading_is_subtraction
#print axioms Bastos.ARC.Etape19.level_erased
#print axioms Bastos.ARC.Etape19.projection_makes_spectral_hole
#print axioms Bastos.ARC.Etape19.projection_erases_vacuum_level
