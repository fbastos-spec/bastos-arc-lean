/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 7 of the plan: the transfer, a bounded self-adjoint operator on the states.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.
  Relies on Sol v4 (Pas) and v5 (PasNorm: `output_selfAdjoint`) and on step 6.

  Argument.
  1. For f in L², `output C N p f` is measurable (continuous kernel, `heat_cont`) and of L² norm
     at most ‖f‖ (step 6): it defines an element of L².
  2. The map f ↦ output f is linear (linearity of the integral, integrability ensured
     by the bounded kernel on a probability measure).
  3. It is therefore a continuous linear operator of norm at most 1.
  4. It is self-adjoint by `output_selfAdjoint` (v5).
-/
import PasNorm
import Etape6

noncomputable section
namespace Bastos.ARC.Etape7
open YangMills MeasureTheory Bastos.ARC.V4 YM.Slice Filter
open scoped ENNReal

variable {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)

private theorem output_memLp (hb : 0 ≤ C.beta N p) (f : States C N p) :
    MemLp (output C N p f) 2 (mu C N p) := by
  let X := Leaf g.core YM.timeAxis (C.side N p)
  let K := heat YM.timeAxis (G := g.core) (n := C.side N p) (C.beta N p)
  have hc : Continuous (fun z : X × X => K z.1 z.2) := heat_cont _ _
  have hm : StronglyMeasurable (fun z : X × X => K z.1 z.2 * f z.2) :=
    hc.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
  exact ⟨hm.integral_prod_right'.aestronglyMeasurable,
    (Bastos.ARC.Etape6.transfer_contracts C N p hb f).trans_lt (by finiteness)⟩

private theorem integrable_row (x : Leaf g.core YM.timeAxis (C.side N p)) (f : States C N p) :
    Integrable (fun y => heat YM.timeAxis (C.beta N p) x y * f y) (mu C N p) := by
  have hxy : Continuous (fun y : Leaf g.core YM.timeAxis (C.side N p) => (x,y)) :=
    continuous_const.prodMk continuous_id
  have hc := (heat_cont YM.timeAxis (G := g.core) (n := C.side N p) (C.beta N p)).comp hxy
  obtain ⟨B,hB⟩ := hc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  exact ((Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).bdd_mul
    (c := B) hc.aestronglyMeasurable (Eventually.of_forall hB)

/-- The transfer as a continuous linear operator on the states. -/
def Tr (hb : 0 ≤ C.beta N p) : States C N p →L[ℂ] States C N p := by
  let T (f : States C N p) := (output_memLp C N p hb f).toLp (output C N p f)
  have rep (f : States C N p) : ⇑(T f) =ᵐ[mu C N p] output C N p f :=
    (output_memLp C N p hb f).coeFn_toLp
  let A : States C N p →ₗ[ℂ] States C N p :=
    { toFun := T
      map_add' := by
        intro f h
        apply Lp.ext
        filter_upwards [rep (f+h), Lp.coeFn_add (T f) (T h), rep f, rep h] with x hsum hout hf hh
        change ((T f) + (T h)) x = T f x + T h x at hout
        rw [hsum, hout, hf, hh]
        unfold output Bastos.ARC.Transfert.transferOp
        rw [← integral_add (integrable_row C N p x f) (integrable_row C N p x h)]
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
        unfold output Bastos.ARC.Transfert.transferOp
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        change (c • f) y = c * f y at hy
        rw [hy, mul_left_comm] }
  apply A.mkContinuous 1
  intro f
  change ‖(output_memLp C N p hb f).toLp (output C N p f)‖ ≤ 1 * ‖f‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (by simpa only [Lp.enorm_def] using Bastos.ARC.Etape6.transfer_contracts C N p hb f)

theorem Tr_apply (hb : 0 ≤ C.beta N p) (f : States C N p) :
    ((Tr C N p hb f : States C N p) : _ → ℂ) =ᵐ[mu C N p] output C N p f := by
  exact (output_memLp C N p hb f).coeFn_toLp

theorem Tr_norm_le (hb : 0 ≤ C.beta N p) : ‖Tr C N p hb‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Tr_apply C N p hb f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (by simpa only [Lp.enorm_def] using Bastos.ARC.Etape6.transfer_contracts C N p hb f)

theorem Tr_selfAdjoint (hb : 0 ≤ C.beta N p) : IsSelfAdjoint (Tr C N p hb) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f h
  exact (output_selfAdjoint N p h f _ _ (Tr_apply C N p hb h) (Tr_apply C N p hb f)).symm

-- French names kept as aliases (cited in the memoir and earlier documents).
alias sortie_memLp := output_memLp
alias integrable_ligne := integrable_row
alias Tr_autoadjoint := Tr_selfAdjoint

end Bastos.ARC.Etape7

#print axioms Bastos.ARC.Etape7.Tr_apply
#print axioms Bastos.ARC.Etape7.Tr_norm_le
#print axioms Bastos.ARC.Etape7.Tr_selfAdjoint
