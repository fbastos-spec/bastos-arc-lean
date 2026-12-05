/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
import Etape14
import Etape15

noncomputable section
namespace Bastos.ARC.TauxDuNoyau
open YangMills MeasureTheory Bastos.ARC.V4 YM.Slice Filter
open scoped ENNReal ComplexConjugate

/-- Lower bound for the transition part of the kernel, before the two half-weights. -/
def kernel_minorant (a : YM.Axis) (n : YM.Lattice.Side) (β : ℝ) :=
  Real.exp (-β * (2 * Fintype.card (Tile a n)))

private theorem enclosure {G : YM.Gauge} {n : YM.Lattice.Side} (a : YM.Axis)
    {β : ℝ} (hb : 0 ≤ β) (x y : Leaf G a n) :
    ∃ k : ℝ, heat a β x y = (k : ℂ) ∧
      kernel_minorant a n β * (evenPart a β x * evenPart a β y) ≤ k ∧
      k ≤ evenPart a β x * evenPart a β y := by
  let ν := threads n G a
  have hi := (weight_cont a (G := G) (n := n) β).comp
    (show Continuous (fun u : Thread G a n => (x,y,u)) from by fun_prop)
  have hint : Integrable (weight a β x y) ν :=
    hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hxy : 0 ≤ evenPart a β x * evenPart a β y := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have bounds (u : Thread G a n) :
      kernel_minorant a n β ≤ Real.exp (-β * transition a x y u) ∧ Real.exp (-β * transition a x y u) ≤ 1 := by
    have hlo : 0 ≤ transition a x y u := Finset.sum_nonneg fun i _ => (G.price_range _).1
    have hhi : transition a x y u ≤ 2 * Fintype.card (Tile a n) := by
      unfold transition
      simpa [mul_comm] using Finset.sum_le_sum
        (s := (Finset.univ : Finset (Tile a n))) (fun i _ => (G.price_range (connect a x y u i)).2)
    exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hhi (neg_nonpos.mpr hb)),
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hlo)⟩
  refine ⟨∫ u, weight a β x y u ∂ν, integral_complex_ofReal, ?_, ?_⟩
  · simpa using integral_mono (μ := ν) (integrable_const _) hint
      (fun u => show kernel_minorant a n β * (evenPart a β x * evenPart a β y) ≤ weight a β x y u by
        simpa [weight, mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right (bounds u).1 hxy)
  · simpa using integral_mono (μ := ν) hint (integrable_const _)
      (fun u => show weight a β x y u ≤ evenPart a β x * evenPart a β y by
        simpa [weight, mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right (bounds u).2 hxy)

/-- Self-adjoint transfer: an estimate on the kernel of a linear form
    also bounds the transfer on the orthogonal of the vector of maximal norm. -/
private theorem on_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (sym : T.toLinearMap.IsSymmetric) (Ω : E) (hΩ : ‖Ω‖ = 1)
    (eig : T Ω = (‖T‖ : ℂ) • Ω) (F : E →L[ℂ] ℂ) {b : ℝ} (hb : 0 ≤ b) (hlt : b < ‖T‖)
    (bound : ∀ v, F v = 0 → ‖T v‖ ≤ b * ‖v‖) (f : E) (ho : inner ℂ Ω f = 0) :
    ‖T f‖ ≤ b * ‖f‖ := by
  have hF : F Ω ≠ 0 := by
    intro hz
    have h := bound Ω hz
    simp [eig, norm_smul, hΩ] at h
    exact hlt.not_ge h
  let c := -(F f / F Ω)
  have hz : F (c • Ω + f) = 0 := by simp [c, smul_eq_mul, hF]
  have h := bound _ hz
  have hs := sq_le_sq' (by linarith [norm_nonneg (T (c • Ω + f)), mul_nonneg hb (norm_nonneg (c • Ω + f))]) h
  rw [map_add, map_smul] at hs
  have hperp : inner ℂ (T Ω) (T f) = 0 := by
    have he : inner ℂ Ω (T f) = inner ℂ (T Ω) f := (sym Ω f).symm
    rw [eig, inner_smul_left, he, eig, inner_smul_left, ho, mul_zero, mul_zero]
  have pyth (x y : E) (hxy : inner ℂ x y = 0) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y hxy
  rw [pyth _ _ (by rw [inner_smul_left, hperp, mul_zero]),
    mul_pow, pyth _ _ (by rw [inner_smul_left, ho, mul_zero])] at hs
  simp only [norm_smul, eig, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg T),
    hΩ, mul_one, mul_pow] at hs
  have hsq : b^2 ≤ ‖T‖^2 := by gcongr
  have hcancel := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖c‖)
  nlinarith [mul_nonneg hb (norm_nonneg f), norm_nonneg (T f)]

private theorem row_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (v : C(X, ℂ)) (f : Lp ℂ 2 μ) : Integrable (fun y => v y * f y) μ :=
  ((Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).bdd_mul
    v.continuous.aestronglyMeasurable (Eventually.of_forall v.norm_coe_le_norm)

set_option maxHeartbeats 600000 in
/-- Explicit local bound on the normalised quotient of the Wilson transfer. -/
theorem contraction_bounded {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (N p : ℕ) :
    contractionNorm (Bastos.ARC.Etape13.builtVacuum C hb) N p ≤
      ENNReal.ofReal (1 - kernel_minorant YM.timeAxis (C.side N p) (C.beta N p)) := by
  let V := Bastos.ARC.Etape13.builtVacuum C hb
  let μ := mu C N p
  let X := Leaf g.core YM.timeAxis (C.side N p)
  let β := C.beta N p
  let T := Bastos.ARC.Etape7.Tr C N p (hb N p)
  let Ω := (V N p).omega
  let m := kernel_minorant YM.timeAxis (C.side N p) β
  let k (x y : X) := heat YM.timeAxis β x y
  let H : C(X, ℂ) := ⟨fun x => (evenPart YM.timeAxis β x : ℂ), by
    unfold evenPart potential
    fun_prop⟩
  let F := innerSL ℂ ((ContinuousMap.toLp 2 μ ℂ) (star H))
  have coef (f : States C N p) : F f = ∫ y, H y * f y ∂μ := by
    change inner ℂ ((ContinuousMap.toLp 2 μ ℂ) (star H)) f = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℂ) (star H)] with y hy
    rw [RCLike.inner_apply', hy]
    simp
  have hm : 0 < m := Real.exp_pos _
  have hm1 : m ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (hb N p)) (by positivity))
  have ht : 0 < ‖T‖ := (V N p).lambda0_pos
  have rembound (x y : X) :
      ‖k x y - ((m : ℂ) * H x) * H y‖ ≤ (1-m) * ‖k x y‖ := by
    obtain ⟨b,hk,hlo,hhi⟩ := enclosure YM.timeAxis (hb N p) x y
    change k x y = (b : ℂ) at hk
    change m * _ ≤ b at hlo
    rw [hk]
    change ‖(b : ℂ) - ((m : ℂ) * (evenPart YM.timeAxis β x : ℂ)) * (evenPart YM.timeAxis β y : ℂ)‖ ≤ _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    have h0 : 0 ≤ b := le_trans (mul_nonneg hm.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) hlo
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h0, abs_of_nonneg (by linarith only [show m * evenPart YM.timeAxis β x * evenPart YM.timeAxis β y ≤ b by simpa only [mul_assoc] using hlo])]
    nlinarith [mul_le_mul_of_nonneg_left hhi hm.le]
  have bound (f : States C N p) (hf : F f = 0) : ‖T f‖ ≤ ((1-m)*‖T‖) * ‖f‖ := by
    have habs : MemLp (fun y => (‖f y‖ : ℂ)) 2 μ := (Lp.memLp f).norm.ofReal
    let w := habs.toLp _
    have hwrep : ∀ᵐ y ∂μ, w y = (‖f y‖ : ℂ) := habs.coeFn_toLp
    have hw : ‖w‖ = ‖f‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (g := ⇑f) (by
        filter_upwards [hwrep] with y hy
        simp [hy] : ∀ᵐ y ∂μ, ‖w y‖ = ‖f y‖)]
    have row (x : X) : ‖output C N p f x‖ ≤ (1-m) * ‖output C N p w x‖ := by
      have hcont := (heat_cont YM.timeAxis (G := g.core) (n := C.side N p) β).comp
        (show Continuous (fun y : X => (x,y)) from continuous_const.prodMk continuous_id)
      let K : C(X, ℂ) := ⟨k x, hcont⟩
      let c := (m : ℂ) * H x
      have iK := row_integrable μ K f
      have iH := (row_integrable μ H f).const_mul c
      have hI : (∫ y, c * (H y * f y) ∂μ) = 0 := by rw [integral_const_mul, ← coef, hf, mul_zero]
      have hrow : output C N p f x = ∫ y, (K y - c * H y) * f y ∂μ := by
        change (∫ y, K y * f y ∂μ) = _
        conv_lhs => rw [← sub_zero (∫ y, K y * f y ∂μ), ← hI, ← integral_sub iK iH]
        apply integral_congr_ae
        filter_upwards with y
        ring
      have iw : output C N p w x = ((∫ y, ‖K y * f y‖ ∂μ : ℝ) : ℂ) := by
        change (∫ y, K y * w y ∂μ) = _
        rw [← integral_complex_ofReal]
        apply integral_congr_ae
        filter_upwards [hwrep] with y hy
        obtain ⟨b,hk,hlo,_⟩ := enclosure YM.timeAxis (hb N p) x y
        have h0 : 0 ≤ b := le_trans (mul_nonneg hm.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) hlo
        change K y = (b : ℂ) at hk
        simp [hy, hk, abs_of_nonneg h0]
      rw [hrow, iw, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        ← integral_const_mul]
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (iK.norm.const_mul (1-m))
      filter_upwards with y
      change ‖(k x y - ((m : ℂ) * H x) * H y) * f y‖ ≤ (1-m) * ‖k x y * f y‖
      rw [norm_mul, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (rembound x y) (norm_nonneg (f y))
    have hnorm : ‖T f‖ ≤ (1-m) * ‖T w‖ := Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [Bastos.ARC.Etape7.Tr_apply C N p (hb N p) f, Bastos.ARC.Etape7.Tr_apply C N p (hb N p) w] with x hx hy
      change T f x = _ at hx
      change T w x = _ at hy
      rw [hx, hy]
      exact row x)
    rw [mul_assoc, ← hw]
    exact hnorm.trans (mul_le_mul_of_nonneg_left (T.le_opNorm w) (sub_nonneg.mpr hm1))
  unfold contractionNorm
  refine iSup_le fun f => iSup_le fun hf => ?_
  apply (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl (by finiteness))).mpr
  have heig : T Ω = (‖T‖ : ℂ) • Ω := (Bastos.ARC.Etape12.positive_vacuum C N p (hb N p)).choose_spec.2.2
  have htf := on_orthogonal T (Bastos.ARC.Etape7.Tr_selfAdjoint C N p (hb N p)).isSymmetric Ω
    (V N p).omega_norm heig F (mul_nonneg (sub_nonneg.mpr hm1) ht.le)
    (by nlinarith [mul_pos hm ht]) bound f hf
  let a := (‖T‖ : ℂ)⁻¹
  have hrep : ⇑(a • T f) =ᵐ[μ] outputNorm V N p f := by
    filter_upwards [Lp.coeFn_smul a (T f), Bastos.ARC.Etape7.Tr_apply C N p (hb N p) f] with x hx hy
    exact hx.trans (congrArg (a * ·) hy)
  rw [← eLpNorm_congr_ae hrep, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm f,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hm1)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_smul, show ‖a‖ = ‖T‖⁻¹ by simp [a]]
  rw [← div_eq_inv_mul, div_le_iff₀ ht]
  linarith only [show ‖T f‖ ≤ (1-m)*‖f‖*‖T‖ by simpa only [mul_assoc, mul_comm ‖f‖ ‖T‖] using htf]

/-- Explicit guaranteed rate, including when β = 0. -/
theorem explicit_rate {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (N p : ℕ) :
    let m := kernel_minorant YM.timeAxis (C.side N p) (C.beta N p)
    let d := -Real.log (1 - m / 2) / C.S.a N
    0 < d ∧ contractionNorm (Bastos.ARC.Etape13.builtVacuum C hb) N p ≤
      ENNReal.ofReal (1 / Real.exp (d * C.S.a N)) := by
  dsimp only
  let m := kernel_minorant YM.timeAxis (C.side N p) (C.beta N p)
  have h0 : 0 < m := Real.exp_pos _
  have h1 : m ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (hb N p)) (by positivity))
  have hpos : 0 < 1 - m / 2 := by linarith
  have hlt : 1 - m / 2 < 1 := by linarith
  refine ⟨div_pos (neg_pos.mpr (Real.log_neg hpos hlt)) (C.S.a_pos N), ?_⟩
  rw [div_mul_cancel₀ _ (C.S.a_pos N).ne', Real.exp_neg, Real.exp_log hpos, one_div, inv_inv]
  exact (contraction_bounded C hb N p).trans (ENNReal.ofReal_le_ofReal (by change 1-m ≤ 1-m/2; linarith))

/-- With strictly positive quotients, the spiral is equivalent to the growth of the exact rate. -/
theorem rate_comparison (S : YM.Schedule) (N : ℕ) {q q' : ℝ} (hq : 0 < q) (hq' : 0 < q') :
    q' ^ (S.block N).val ≤ q ↔ -Real.log q / S.a N ≤ -Real.log q' / S.a (N + 1) := by
  rw [← Real.log_le_log_iff (pow_pos hq' _) hq, Real.log_pow,
    div_le_div_iff₀ (S.a_pos N) (S.a_pos (N+1)), Bastos.ARC.Etape15.spacing_eq_block_mul_next_spacing S N]
  rw [← mul_assoc, mul_le_mul_iff_left₀ (S.a_pos (N+1))]
  constructor <;> intro h <;> linarith

-- French names kept as aliases (cited in the memoir and earlier documents).
alias minorant := kernel_minorant
alias encadrement := enclosure
alias sur_orthogonal := on_orthogonal
alias ligne_integrable := row_integrable
alias contraction_bornee := contraction_bounded
alias taux_explicite := explicit_rate
alias comparaison_taux := rate_comparison

end Bastos.ARC.TauxDuNoyau
#print axioms Bastos.ARC.TauxDuNoyau.contraction_bounded
#print axioms Bastos.ARC.TauxDuNoyau.explicit_rate
#print axioms Bastos.ARC.TauxDuNoyau.rate_comparison
