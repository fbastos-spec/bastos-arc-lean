/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 6 du plan : le transfert n'agrandit aucun état.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.
  S'appuie sur les modules de Sol v4 (Pas, PasCentre) et v5 (PasNorm).

  Argument (à transcrire en preuve, sans changer l'énoncé).
  1. Le noyau `heat a β x y` est réel et compris entre 0 et 1 quand β ≥ 0
     (PasCentre.lean : `poids_au_plus_un`, et l'encadrement de `noyau_centre`).
  2. La mesure `mu C N p` est une mesure de probabilité.
  3. Donc, pour tout x : ‖T f (x)‖ ≤ ∫ ‖f‖ dμ ≤ ‖f‖₂ (Cauchy-Schwarz sur une mesure de
     probabilité, comme dans `norme_action_centree`, sans le centrage).
  4. Une fonction bornée en tout point par ‖f‖₂, sur une mesure de probabilité, a une norme L²
     au plus ‖f‖₂.
  C'est la même voie que `contraction_demie`, avec le noyau K au lieu de K − 1/2.
-/
import PasNorm

namespace Bastos.ARC.Etape6
open YangMills MeasureTheory Bastos.ARC.V4 YM YM.Slice Filter
open scoped ENNReal

private theorem poids_au_plus_un {G : Gauge} {n : Lattice.Side} {a : YM.Axis}
    {β : ℝ} (hb : 0 ≤ β) (x y : Leaf G a n) (u : Thread G a n) : weight a β x y u ≤ 1 := by
  have pot (v : Leaf G a n) : 0 ≤ potential a v :=
    Finset.sum_nonneg fun i _ => (G.price_range _).1
  have tr : 0 ≤ transition a x y u := Finset.sum_nonneg fun i _ => (G.price_range _).1
  have ep (v : Leaf G a n) : evenPart a β v ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (pot v)) (by norm_num))
  have et : Real.exp (-β * transition a x y u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) tr)
  unfold weight
  exact mul_le_one₀ (mul_le_one₀ (ep x) (Real.exp_pos _).le et) (Real.exp_pos _).le (ep y)

private theorem norme_noyau_le_un {G : Gauge} {n : Lattice.Side} {a : YM.Axis}
    {β : ℝ} (hb : 0 ≤ β) (x y : Leaf G a n) : ‖heat a β x y‖ ≤ 1 := by
  let b := ∫ u, weight a β x y u ∂(threads n G a)
  have hlo : 0 ≤ b := integral_nonneg fun u => (weight_pos a β x y u).le
  have hhi : b ≤ 1 := by
    have h := integral_mono_of_nonneg (μ := threads n G a)
      (Eventually.of_forall fun u => (weight_pos a β x y u).le) (integrable_const (1:ℝ))
      (Eventually.of_forall (poids_au_plus_un hb x y))
    simpa [b] using h
  have he : heat a β x y = (b : ℂ) := integral_complex_ofReal
  simpa only [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlo] using hhi

/-- Le transfert brut n'agrandit aucun état : sa norme est au plus 1. -/
theorem transfert_contracte {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p) (f : Etat C N p) :
    eLpNorm (sortie C N p f) 2 (mu C N p) ≤ ‖f‖ₑ := by
  let K := heat YM.timeAxis (G := g.core) (n := C.side N p) (C.beta N p)
  have point (x : Leaf g.core YM.timeAxis (C.side N p)) : ‖sortie C N p f x‖ₑ ≤ ‖f‖ₑ := by
    change ‖∫ y, K x y * f y ∂(mu C N p)‖ₑ ≤ ‖f‖ₑ
    calc
      _ ≤ ∫⁻ y, ‖K x y * f y‖ₑ ∂(mu C N p) := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, ‖f y‖ₑ ∂(mu C N p) := by
        apply lintegral_mono
        intro y
        change ‖K x y * f y‖ₑ ≤ ‖f y‖ₑ
        rw [← ofReal_norm, ← ofReal_norm (f y), norm_mul]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_left (norm_nonneg _) (norme_noyau_le_un hb x y))
      _ = eLpNorm (⇑f) 1 (mu C N p) := (eLpNorm_one_eq_lintegral_enorm).symm
      _ ≤ ‖f‖ₑ := by
        rw [Lp.enorm_def]
        exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f)
  simpa using (eLpNorm_le_of_ae_enorm_bound (μ := mu C N p) (p := 2) (Eventually.of_forall point))

end Bastos.ARC.Etape6

#print axioms Bastos.ARC.Etape6.transfert_contracte
