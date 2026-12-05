/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
import Etape14
import Etape17

open YangMills MeasureTheory Filter Bastos.ARC.V4
open scoped ENNReal Topology

namespace Bastos.ARC.VerificationGoulot

/-- The constructed transfer has a strictly positive physical rate at fixed indices. -/
theorem rate_at_fixed_indices {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (N p : ℕ) :
    ∃ d : ℝ, 0 < d ∧ contractionNorm (Bastos.ARC.Etape13.builtVacuum C hb) N p ≤
      ENNReal.ofReal (1 / Real.exp (d * C.S.a N)) := by
  have hq := Bastos.ARC.Etape14.torsion_costs_every_turn C hb N p
  obtain ⟨r, hqr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq
  have hr0 : (0 : ℝ) < (r : ℝ) := by
    have h : (0 : ℝ≥0∞) < r := lt_of_le_of_lt bot_le hqr
    exact_mod_cast h
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  refine ⟨-Real.log r / C.S.a N, div_pos (neg_pos.mpr (Real.log_neg hr0 hr1)) (C.S.a_pos N), ?_⟩
  rw [div_mul_cancel₀ _ (C.S.a_pos N).ne', Real.exp_neg, Real.exp_log hr0, one_div, inv_inv,
    ENNReal.ofReal_coe_nnreal]
  exact hqr.le

/-- Numerical profile on the repository's schedule, independent of the transfer. -/
noncomputable def profile (S : YM.Schedule) (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(S.a N)^2))

/-- The bottleneck equals one at each block and the profile is strictly below one,
    while this profile admits no common positive physical rate. -/
theorem uniform_passage_test (S : YM.Schedule) :
    (∀ N, ((S.block N).val - (S.block N).val / 2) - (S.block N).val / 2 = 1) ∧
    (∀ N, profile S N < 1) ∧
    ¬ ∃ d : ℝ, 0 < d ∧ ∀ N, profile S N ≤ ENNReal.ofReal (1 / Real.exp (d * S.a N)) := by
  refine ⟨fun N => (Bastos.ARC.Etape17.on_their_block S N).1, ?_, ?_⟩
  · intro N
    apply ENNReal.ofReal_lt_one.mpr
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos (S.a_pos N)))
  · rintro ⟨d, hd, h⟩
    obtain ⟨N, hN⟩ := (S.shrinks.eventually_lt_const hd).exists
    have hbound := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h N)
    rw [one_div, ← Real.exp_neg, Real.exp_le_exp] at hbound
    nlinarith [mul_pos (S.a_pos N) (sub_pos.mpr hN)]

-- French names kept as aliases (cited in the memoir and earlier documents).
alias taux_a_indices_fixes := rate_at_fixed_indices
alias profil := profile
alias test_du_passage_uniforme := uniform_passage_test

end Bastos.ARC.VerificationGoulot

#print axioms Bastos.ARC.VerificationGoulot.rate_at_fixed_indices
#print axioms Bastos.ARC.VerificationGoulot.uniform_passage_test
