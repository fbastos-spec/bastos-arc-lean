/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 2 du plan : le siège. Leur énergie de plaquette est nulle exactement à l'identité.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Argument. Pour P unitaire de taille m, chaque coefficient vérifie ‖P i j‖ ≤ 1. Donc
  Re (P i i) ≤ 1, et Re tr P ≤ m. Si Re tr P = m, chaque Re (P i i) vaut 1, donc P i i = 1
  (module au plus 1, partie réelle 1). La colonne i de P a une norme 1 (star P * P = 1),
  et son coefficient diagonal vaut déjà 1 : les autres coefficients sont nuls. Donc P = 1.
-/
import ChallengeSpec

namespace Bastos.ARC.Etape2
open Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Chaque coefficient diagonal d'une matrice unitaire a une partie réelle au plus 1. -/
theorem re_diag_le_un {P : Matrix m m ℂ} (hP : P ∈ unitaryGroup m ℂ) (i : m) :
    (P i i).re ≤ 1 :=
  (Complex.re_le_norm _).trans (by simpa using entry_norm_bound_of_unitary hP i i)

/-- La partie réelle de la trace est au plus la taille. -/
theorem re_trace_le {P : Matrix m m ℂ} (hP : P ∈ unitaryGroup m ℂ) :
    (trace P).re ≤ Fintype.card m := by
  rw [trace, Complex.re_sum]
  calc ∑ i, (P i i).re ≤ ∑ _i : m, (1 : ℝ) := Finset.sum_le_sum fun i _ => re_diag_le_un hP i
    _ = Fintype.card m := by simp

/-- Le siège : Re tr P atteint la taille exactement à l'identité. -/
theorem siege_iff {P : Matrix m m ℂ} (hP : P ∈ unitaryGroup m ℂ) :
    (trace P).re = Fintype.card m ↔ P = 1 := by
  constructor
  · intro h
    -- chaque diagonal a une partie réelle 1
    have hre : ∀ i, (P i i).re = 1 := by
      have hs : ∑ i, (P i i).re = ∑ _i : m, (1 : ℝ) := by
        rw [← Complex.re_sum]; simpa [trace] using h
      intro i
      exact le_antisymm (re_diag_le_un hP i)
        ((Finset.sum_eq_sum_iff_of_le (fun j _ => re_diag_le_un hP j)).mp hs i
          (Finset.mem_univ i)).ge
    -- donc chaque diagonal vaut 1
    have hdiag : ∀ i, P i i = 1 := by
      intro i
      have hn : ‖P i i‖ ≤ 1 := entry_norm_bound_of_unitary hP i i
      have hsq : (P i i).re ^ 2 + (P i i).im ^ 2 ≤ 1 := by
        have := Complex.sq_norm (P i i)
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg (P i i)]
      apply Complex.ext
      · simpa using hre i
      · have : (P i i).im ^ 2 ≤ 0 := by rw [hre i] at hsq; linarith
        simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
    -- la colonne i a une norme 1 et son diagonal vaut 1 : le reste est nul
    have hcol : ∀ i, (star P * P) i i = 1 := by
      intro i
      have := (mem_unitaryGroup_iff').mp hP
      rw [this]; simp
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · have h1 := hcol j
      simp only [mul_apply, star_apply, RCLike.star_def] at h1
      -- ∑ k, conj (P k j) * P k j = 1, et le terme k = j vaut déjà 1
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k => (starRingEnd ℂ) (P k j) * P k j) (Finset.mem_univ j)
      rw [h1, hdiag j, map_one, one_mul] at hsplit
      have hz : ∑ k ∈ Finset.univ.erase j, (starRingEnd ℂ) (P k j) * P k j = 0 := by
        linear_combination hsplit
      have hnn : ∀ k ∈ Finset.univ.erase j, 0 ≤ ((starRingEnd ℂ) (P k j) * P k j).re := by
        intro k _; rw [← Complex.normSq_eq_conj_mul_self]; exact Complex.normSq_nonneg _
      have hre0 := congrArg Complex.re hz
      rw [Complex.re_sum, Complex.zero_re] at hre0
      have hk := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre0 i (by simp [hij])
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_zero] at hk
      simp [hk, one_apply, hij]
  · rintro rfl
    simp [trace]

end Bastos.ARC.Etape2

#print axioms Bastos.ARC.Etape2.re_trace_le
#print axioms Bastos.ARC.Etape2.siege_iff
