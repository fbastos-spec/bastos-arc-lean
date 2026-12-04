/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 7 du plan : le transfert, opérateur borné et autoadjoint sur les états.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.
  S'appuie sur Sol v4 (Pas) et v5 (PasNorm : `sortie_autoadjoint`) et sur l'étape 6.

  Argument.
  1. Pour f dans L², `sortie C N p f` est mesurable (noyau continu, `heat_cont`) et de norme L²
     au plus ‖f‖ (étape 6) : elle définit un élément de L².
  2. L'application f ↦ sortie f est linéaire (linéarité de l'intégrale, intégrabilité assurée
     par le noyau borné sur une mesure de probabilité).
  3. Elle est donc un opérateur linéaire continu de norme au plus 1.
  4. Elle est autoadjointe par `sortie_autoadjoint` (v5).
-/
import PasNorm
import Etape6

noncomputable section
namespace Bastos.ARC.Etape7
open YangMills MeasureTheory Bastos.ARC.V4 YM.Slice Filter
open scoped ENNReal

variable {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)

private theorem sortie_memLp (hb : 0 ≤ C.beta N p) (f : Etat C N p) :
    MemLp (sortie C N p f) 2 (mu C N p) := by
  let X := Leaf g.core YM.timeAxis (C.side N p)
  let K := heat YM.timeAxis (G := g.core) (n := C.side N p) (C.beta N p)
  have hc : Continuous (fun z : X × X => K z.1 z.2) := heat_cont _ _
  have hm : StronglyMeasurable (fun z : X × X => K z.1 z.2 * f z.2) :=
    hc.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
  exact ⟨hm.integral_prod_right'.aestronglyMeasurable,
    (Bastos.ARC.Etape6.transfert_contracte C N p hb f).trans_lt (by finiteness)⟩

private theorem integrable_ligne (x : Leaf g.core YM.timeAxis (C.side N p)) (f : Etat C N p) :
    Integrable (fun y => heat YM.timeAxis (C.beta N p) x y * f y) (mu C N p) := by
  have hxy : Continuous (fun y : Leaf g.core YM.timeAxis (C.side N p) => (x,y)) :=
    continuous_const.prodMk continuous_id
  have hc := (heat_cont YM.timeAxis (G := g.core) (n := C.side N p) (C.beta N p)).comp hxy
  obtain ⟨B,hB⟩ := hc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  exact ((Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).bdd_mul
    (c := B) hc.aestronglyMeasurable (Eventually.of_forall hB)

/-- Le transfert comme opérateur linéaire continu sur les états. -/
def Tr (hb : 0 ≤ C.beta N p) : Etat C N p →L[ℂ] Etat C N p := by
  let T (f : Etat C N p) := (sortie_memLp C N p hb f).toLp (sortie C N p f)
  have rep (f : Etat C N p) : ⇑(T f) =ᵐ[mu C N p] sortie C N p f :=
    (sortie_memLp C N p hb f).coeFn_toLp
  let A : Etat C N p →ₗ[ℂ] Etat C N p :=
    { toFun := T
      map_add' := by
        intro f h
        apply Lp.ext
        filter_upwards [rep (f+h), Lp.coeFn_add (T f) (T h), rep f, rep h] with x hsum hout hf hh
        change ((T f) + (T h)) x = T f x + T h x at hout
        rw [hsum, hout, hf, hh]
        unfold sortie Bastos.ARC.Transfert.transfert
        rw [← integral_add (integrable_ligne C N p x f) (integrable_ligne C N p x h)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f h] with y hy
        change (f+h) y = f y + h y at hy
        rw [hy, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [rep (c • f), Lp.coeFn_smul c (T f), rep f] with x hcf hout hf
        change (c • T f) x = c * T f x at hout
        change T (c • f) x = (c • T f) x
        rw [hcf, hout, hf]
        unfold sortie Bastos.ARC.Transfert.transfert
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        change (c • f) y = c * f y at hy
        rw [hy, mul_left_comm] }
  apply A.mkContinuous 1
  intro f
  change ‖(sortie_memLp C N p hb f).toLp (sortie C N p f)‖ ≤ 1 * ‖f‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (by simpa only [Lp.enorm_def] using Bastos.ARC.Etape6.transfert_contracte C N p hb f)

theorem Tr_apply (hb : 0 ≤ C.beta N p) (f : Etat C N p) :
    ((Tr C N p hb f : Etat C N p) : _ → ℂ) =ᵐ[mu C N p] sortie C N p f := by
  exact (sortie_memLp C N p hb f).coeFn_toLp

theorem Tr_norm_le (hb : 0 ≤ C.beta N p) : ‖Tr C N p hb‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Tr_apply C N p hb f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (by simpa only [Lp.enorm_def] using Bastos.ARC.Etape6.transfert_contracte C N p hb f)

theorem Tr_autoadjoint (hb : 0 ≤ C.beta N p) : IsSelfAdjoint (Tr C N p hb) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f h
  exact (sortie_autoadjoint N p h f _ _ (Tr_apply C N p hb h) (Tr_apply C N p hb f)).symm

end Bastos.ARC.Etape7

#print axioms Bastos.ARC.Etape7.Tr_apply
#print axioms Bastos.ARC.Etape7.Tr_norm_le
#print axioms Bastos.ARC.Etape7.Tr_autoadjoint
