/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 8 du plan : la norme d'un opérateur à noyau est au plus le maximum du noyau.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Lean 4.32, Mathlib 81a5d257 (révision 3456e5e du dépôt).

  À quoi sert cette étape : à l'étape 10, on approchera le noyau `heat` par des noyaux de
  rang fini. Cette inégalité, appliquée à la différence des deux noyaux, dira que les
  opérateurs se rapprochent en norme.

  Argument (la même voie que l'étape 6, avec une borne M au lieu de 1).
  1. Pour tout x : ‖∫ k x y · f y dμ‖ ≤ M · ∫ ‖f‖ dμ ≤ M · ‖f‖₂, puisque μ est une
     mesure de probabilité (Cauchy-Schwarz).
  2. Une fonction bornée en tout point par M · ‖f‖₂, sur une mesure de probabilité, a une
     norme L² au plus M · ‖f‖₂.
-/
import Mathlib

noncomputable section
namespace Bastos.ARC.Etape8
open MeasureTheory

/-- L'action d'un noyau borné par M sur une mesure de probabilité a une norme L²
    au plus M fois celle de f. -/
theorem norme_noyau_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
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

end Bastos.ARC.Etape8

#print axioms Bastos.ARC.Etape8.norme_noyau_le
