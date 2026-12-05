/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 8 of the plan: the norm of a kernel operator is at most the maximum of the kernel.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Lean 4.32, Mathlib 81a5d257 (repository revision 3456e5e).

  What this step is for: at step 10, the kernel `heat` will be approached by finite-rank
  kernels. This inequality, applied to the difference of the two kernels, will say that the
  operators get close in norm.

  Argument (same route as step 6, with a bound M instead of 1).
  1. For every x: ‖∫ k x y · f y dμ‖ ≤ M · ∫ ‖f‖ dμ ≤ M · ‖f‖₂, since μ is a
     probability measure (Cauchy-Schwarz).
  2. A function bounded at every point by M · ‖f‖₂, on a probability measure, has
     L² norm at most M · ‖f‖₂.
-/
import Mathlib

noncomputable section
namespace Bastos.ARC.Etape8
open MeasureTheory

/-- The action of a kernel bounded by M on a probability measure has L² norm
    at most M times that of f. -/
theorem kernel_norm_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (k : X → X → ℂ) (hk : StronglyMeasurable (Function.uncurry k))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x y, ‖k x y‖ ≤ M) (f : Lp ℂ 2 μ) :
    eLpNorm (fun x => ∫ y, k x y * f y ∂μ) 2 μ ≤ ENNReal.ofReal M * ‖f‖ₑ := by
  have hf : Integrable (fun y => f y) μ := (Lp.memLp f).integrable (by norm_num)
  have point (x : X) : ‖∫ y, k x y * f y ∂μ‖ ≤ M * ∫ y, ‖f y‖ ∂μ := by
    have hrow : StronglyMeasurable (k x) := hk.comp_measurable measurable_prodMk_left
    have hprod := hf.bdd_mul hrow.aestronglyMeasurable (Filter.Eventually.of_forall (hM x))
    calc
      _ ≤ ∫ y, ‖k x y * f y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, M * ‖f y‖ ∂μ := by
        apply integral_mono hprod.norm (hf.norm.const_mul M)
        intro y
        change ‖k x y * f y‖ ≤ M * ‖f y‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM x y) (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  have hL1 : eLpNorm (⇑f) 1 μ ≤ ‖f‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f)
  have bound (x : X) : ‖∫ y, k x y * f y ∂μ‖ₑ ≤ ENNReal.ofReal M * ‖f‖ₑ := by
    rw [← ofReal_norm]
    calc
      _ ≤ ENNReal.ofReal (M * ∫ y, ‖f y‖ ∂μ) := ENNReal.ofReal_le_ofReal (point x)
      _ = ENNReal.ofReal M * eLpNorm (⇑f) 1 μ := by
        rw [ENNReal.ofReal_mul hM0, ofReal_integral_norm_eq_lintegral_enorm hf,
          eLpNorm_one_eq_lintegral_enorm]
      _ ≤ _ := mul_le_mul_right hL1 _
  simpa using (eLpNorm_le_of_ae_enorm_bound (μ := μ) (p := 2) (Filter.Eventually.of_forall bound))

-- French names kept as aliases (cited in the memoir and earlier documents).
alias norme_noyau_le := kernel_norm_le

end Bastos.ARC.Etape8

#print axioms Bastos.ARC.Etape8.kernel_norm_le
