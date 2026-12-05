/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
import Etape29
import Etape19

noncomputable section
namespace Bastos.ARC.Memoire
open Matrix
open scoped ComplexConjugate

/-- Quantified form of the radial result of La Cinquième Paire, §5. -/
theorem inversion_below_every_threshold (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ R : ℝ, r < R ∧ 0 < r ^ 2 / R ∧ r ^ 2 / R < δ := by
  let R := max r (r ^ 2 / δ) + 1
  have hR : r < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hD : r ^ 2 / δ < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  refine ⟨R, hR, div_pos (sq_pos_of_pos hr) (hr.trans hR), ?_⟩
  exact (div_lt_iff₀ (hr.trans hR)).mpr (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hD)

/-- Translating all energies translates exactly the two edges of the band. -/
theorem band_translated_iff (S : Set ℝ) (b δ : ℝ) :
    (∀ E ∈ S, ¬ (0 < Bastos.ARC.Etape19.H_eff b E ∧ Bastos.ARC.Etape19.H_eff b E < δ)) ↔
    (∀ E ∈ S, ¬ (b < E ∧ E < b + δ)) := by
  simp only [Bastos.ARC.Etape19.H_eff, sub_pos, sub_lt_iff_lt_add, add_comm δ b]

/-- On SU(3), a diagonal family realises every value between 0 and 4/3. -/
theorem diagonal_energies (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 4 / 3) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℂ,
      P ∈ specialUnitaryGroup (Fin 3) ℂ ∧ Bastos.ARC.Etape18.energy P = e := by
  let x : ℝ := 1 - 3 * e / 2
  have ha : -1 ≤ x := by dsimp [x]; linarith
  have hb : x ≤ 1 := by dsimp [x]; linarith
  have hs : 0 ≤ 1 - x ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ 1-x)]
  let z : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩
  have hz : z * conj z = 1 := by
    apply Complex.ext
    · change x * x - Real.sqrt (1-x^2) * (-Real.sqrt (1-x^2)) = 1
      nlinarith [Real.sq_sqrt hs]
    · change x * (-Real.sqrt (1-x^2)) + Real.sqrt (1-x^2) * x = 0
      ring
  let v : Fin 3 → ℂ := ![z, conj z, 1]
  refine ⟨diagonal v, mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [v, hz, mul_comm]
  · rw [det_diagonal, Fin.prod_univ_three]
    simpa [v] using hz
  · unfold Bastos.ARC.Etape18.energy
    rw [trace_diagonal, Fin.sum_univ_three]
    simp [v, z, x]
    ring

/-- The band of the three central matrices of step 29 fills up near zero
    when all matrices of SU(3) are allowed. This is the plaquette energy. -/
theorem plaquette_below_every_threshold (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℂ, P ∈ specialUnitaryGroup (Fin 3) ℂ ∧
      0 < Bastos.ARC.Etape18.energy P ∧ Bastos.ARC.Etape18.energy P < δ := by
  let e := min (δ / 2) 1
  have he : 0 < e := lt_min (half_pos hδ) zero_lt_one
  obtain ⟨P, hP, hE⟩ := diagonal_energies e he.le ((min_le_right _ _).trans (by norm_num))
  exact ⟨P, hP, hE ▸ he, hE ▸ lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩
-- French names kept as aliases (cited in the memoir and earlier documents).
alias inversion_sous_tout_seuil := inversion_below_every_threshold
alias bande_translatee_iff := band_translated_iff
alias energies_diagonales := diagonal_energies
alias plaquette_sous_tout_seuil := plaquette_below_every_threshold

end Bastos.ARC.Memoire

#print axioms Bastos.ARC.Memoire.inversion_below_every_threshold
#print axioms Bastos.ARC.Memoire.band_translated_iff
#print axioms Bastos.ARC.Memoire.diagonal_energies
#print axioms Bastos.ARC.Memoire.plaquette_below_every_threshold
