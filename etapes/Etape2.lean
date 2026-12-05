/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 2 of the plan: the seat. Their plaquette energy is zero exactly at the identity.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Argument. For P unitary of size m, every entry satisfies ‖P i j‖ ≤ 1. Hence
  Re (P i i) ≤ 1, and Re tr P ≤ m. If Re tr P = m, every Re (P i i) equals 1, hence P i i = 1
  (modulus at most 1, real part 1). Column i of P has norm 1 (star P * P = 1),
  and its diagonal entry already equals 1: the other entries vanish. Hence P = 1.
-/
import ChallengeSpec

namespace Bastos.ARC.Etape2
open Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Every diagonal entry of a unitary matrix has real part at most 1. -/
theorem re_diag_le_one {P : Matrix m m ℂ} (hP : P ∈ unitaryGroup m ℂ) (i : m) :
    (P i i).re ≤ 1 :=
  (Complex.re_le_norm _).trans (by simpa using entry_norm_bound_of_unitary hP i i)

/-- The real part of the trace is at most the size. -/
theorem re_trace_le {P : Matrix m m ℂ} (hP : P ∈ unitaryGroup m ℂ) :
    (trace P).re ≤ Fintype.card m := by
  rw [trace, Complex.re_sum]
  calc ∑ i, (P i i).re ≤ ∑ _i : m, (1 : ℝ) := Finset.sum_le_sum fun i _ => re_diag_le_one hP i
    _ = Fintype.card m := by simp

/-- The seat: Re tr P reaches the size exactly at the identity. -/
theorem seat_iff {P : Matrix m m ℂ} (hP : P ∈ unitaryGroup m ℂ) :
    (trace P).re = Fintype.card m ↔ P = 1 := by
  constructor
  · intro h
    -- every diagonal entry has real part 1
    have hre : ∀ i, (P i i).re = 1 := by
      have hs : ∑ i, (P i i).re = ∑ _i : m, (1 : ℝ) := by
        rw [← Complex.re_sum]; simpa [trace] using h
      intro i
      exact le_antisymm (re_diag_le_one hP i)
        ((Finset.sum_eq_sum_iff_of_le (fun j _ => re_diag_le_one hP j)).mp hs i
          (Finset.mem_univ i)).ge
    -- hence every diagonal entry equals 1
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
    -- column i has norm 1 and its diagonal entry is 1: the rest vanishes
    have hcol : ∀ i, (star P * P) i i = 1 := by
      intro i
      have := (mem_unitaryGroup_iff').mp hP
      rw [this]; simp
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · have h1 := hcol j
      simp only [mul_apply, star_apply, RCLike.star_def] at h1
      -- ∑ k, conj (P k j) * P k j = 1, and the term k = j already equals 1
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

-- French names kept as aliases (cited in the memoir and earlier documents).
alias re_diag_le_un := re_diag_le_one
alias siege_iff := seat_iff

end Bastos.ARC.Etape2

#print axioms Bastos.ARC.Etape2.re_trace_le
#print axioms Bastos.ARC.Etape2.seat_iff
