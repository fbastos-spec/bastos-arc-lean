/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 12 of the plan: the positive vacuum (Perron), and the transfer is not zero.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Argument for 12a. The kernel is strictly positive: `weight_pos` (Hamilton.lean), averaged
  in `heat`. For the constant function 1: ⟨1, Tr 1⟩ = ∫∫ heat x y dμ dμ > 0. Hence Tr ≠ 0.

  Argument for 12b (Perron, written by Sol in v5).
  Let u be a unit vector, Tr u = λ u, ‖λ‖ = ‖Tr‖ (step 11). Set w = |u|, the pointwise
  modulus, seen in L²; then ‖w‖ = ‖u‖ = 1.
  1. ‖Tr‖ = ‖⟨u, Tr u⟩‖ ≤ ⟨w, Tr w⟩, since the kernel is pointwise positive:
     |∫∫ conj(u x) K(x,y) u(y)| ≤ ∫∫ |u x| K(x,y) |u y|.
  2. ⟨w, Tr w⟩ ≤ ‖w‖ · ‖Tr w‖ ≤ ‖Tr‖ (Cauchy-Schwarz, then the operator norm).
  3. All inequalities are equalities. Equality in Cauchy-Schwarz, with ‖w‖ = 1 and
     ⟨w, Tr w⟩ = ‖Tr w‖, gives Tr w = ‖Tr‖ · w.
  The vacuum Ω := w, of value λ₀ := ‖Tr‖ > 0, is pointwise positive.
-/
import Etape11

noncomputable section
namespace Bastos.ARC.Etape12
open YangMills MeasureTheory Bastos.ARC.V4

open YM.Slice Filter
open scoped ENNReal ComplexConjugate

private theorem integral_pos {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] {f : X → ℝ} (hi : Integrable f m)
    (hp : ∀ᵐ x ∂m, 0 < f x) : 0 < ∫ x, f x ∂m := by
  have hn : 0 ≤ᵐ[m] f := hp.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  obtain ⟨x, hx, hx'⟩ := (hp.and he).exists
  exact hx.ne' hx'

private theorem kernel_real_pos {G : YM.Gauge} {n : YM.Lattice.Side} {a : YM.Axis}
    (β : ℝ) (x y : Leaf G a n) : heat a β x y = (‖heat a β x y‖ : ℂ) ∧
      0 < ‖heat a β x y‖ := by
  let b := ∫ u, weight a β x y u ∂(threads n G a)
  have hc :=
    (weight_cont a (G := G) (n := n) β).comp
      (show Continuous (fun u : Thread G a n => (x, y, u)) from by fun_prop)
  have hp : 0 < b := integral_pos
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall (weight_pos a β x y))
  have hK : heat a β x y = (b : ℂ) := integral_complex_ofReal
  rw [hK, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  exact ⟨rfl, hp⟩

/-- 12a. The transfer is not zero: its kernel is strictly positive. -/
theorem transfer_ne_zero {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p) : Bastos.ARC.Etape7.Tr C N p hb ≠ 0 := by
  let m := mu C N p
  let X := Leaf g.core YM.timeAxis (C.side N p)
  let K : X → X → ℂ := heat YM.timeAxis (C.beta N p)
  let e : States C N p := Lp.const 2 m (1 : ℂ)
  let T := Bastos.ARC.Etape7.Tr C N p hb
  have he : ∀ᵐ x ∂m, e x = 1 := Lp.coeFn_const ..
  have row (x : X) : output C N p e x = ((∫ y, ‖K x y‖ ∂m : ℝ) : ℂ) := by
    change (∫ y, K x y * e y ∂m) = _
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy, mul_one]
    exact (kernel_real_pos _ x y).1
  have hp (x : X) : 0 < ∫ y, ‖K x y‖ ∂m := by
    have hc := (heat_cont YM.timeAxis (G := g.core) (n := C.side N p) (C.beta N p)).comp
      (show Continuous (fun y : X => (x,y)) from continuous_const.prodMk continuous_id)
    exact integral_pos
      (hc.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun y => (kernel_real_pos _ x y).2)
  have hinner : 0 < (inner ℂ e (T e)).re := by
    rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner (𝕜 := ℂ) e (T e))]
    apply integral_pos (L2.integrable_inner (𝕜 := ℂ) e (T e)).re
    filter_upwards [he, Bastos.ARC.Etape7.Tr_apply C N p hb e] with x hx hTx
    change T e x = output C N p e x at hTx
    simpa only [RCLike.inner_apply', hx, hTx, row, map_one, one_mul, Complex.ofReal_re,
      RCLike.re_to_complex] using hp x
  intro hzero
  change T = 0 at hzero
  simp [hzero] at hinner

/-- 12b. Perron: there is a positive unit vacuum, with eigenvalue exactly ‖Tr‖. -/
theorem positive_vacuum {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p) :
    ∃ w : States C N p, ‖w‖ = 1 ∧ (∀ᵐ x ∂(mu C N p), (0 : ℝ) ≤ (w x).re ∧ (w x).im = 0) ∧
      Bastos.ARC.Etape7.Tr C N p hb w = (‖Bastos.ARC.Etape7.Tr C N p hb‖ : ℂ) • w := by
  let m := mu C N p
  let X := Leaf g.core YM.timeAxis (C.side N p)
  let K : X → X → ℂ := heat YM.timeAxis (C.beta N p)
  let T := Bastos.ARC.Etape7.Tr C N p hb
  obtain ⟨lam, u, hu, hlam, heig⟩ :=
    Bastos.ARC.Etape11.extremal_eigenvector C N p hb (transfer_ne_zero C N p hb)
  change T u = lam • u at heig
  have hm : MemLp (fun x => (‖u x‖ : ℂ)) 2 m := (Lp.memLp u).norm.ofReal
  let w := hm.toLp _
  have hwrep : ∀ᵐ x ∂m, w x = (‖u x‖ : ℂ) := hm.coeFn_toLp
  have hw : ‖w‖ = 1 := by
    rw [← hu, Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (g := ⇑u) (by
      filter_upwards [hwrep] with x hx
      simp [hx] : ∀ᵐ x ∂m, ‖w x‖ = ‖u x‖)]
  refine ⟨w, hw, hwrep.mono (fun x hx => by simp [hx]), ?_⟩
  let b (x : X) := ∫ y, ‖K x y * u y‖ ∂m
  have row (x : X) : output C N p w x = (b x : ℂ) := by
    change (∫ y, K x y * w y ∂m) = _
    unfold b
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hwrep] with y hy
    rw [hy, norm_mul, Complex.ofReal_mul]
    exact congrArg (· * (‖u y‖ : ℂ)) (kernel_real_pos _ x y).1
  have dom : ‖inner ℂ u (T u)‖ ≤ (inner ℂ w (T w)).re := by
    rw [L2.inner_def, L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner (𝕜 := ℂ) w (T w))]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (L2.integrable_inner (𝕜 := ℂ) u (T u)).norm
      (L2.integrable_inner (𝕜 := ℂ) w (T w)).re ?_)
    filter_upwards [hwrep, Bastos.ARC.Etape7.Tr_apply C N p hb u, Bastos.ARC.Etape7.Tr_apply C N p hb w]
      with x hx hTu hTw
    change T u x = output C N p u x at hTu
    change T w x = output C N p w x at hTw
    have hrow : ‖output C N p u x‖ ≤ b x := norm_integral_le_integral_norm _
    simpa only [RCLike.inner_apply', hx, hTu, hTw, row, norm_mul, RCLike.norm_conj,
      Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
      using (mul_le_mul_of_nonneg_left hrow (norm_nonneg (u x)))
  have lower : ‖T‖ ≤ (inner ℂ w (T w)).re := by
    simpa [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, hlam, T] using dom
  have upper : ‖T w‖ ≤ ‖T‖ := by simpa [hw] using T.le_opNorm w
  have cs : (inner ℂ w (T w)).re ≤ ‖T w‖ := by
    simpa [hw] using re_inner_le_norm (𝕜 := ℂ) w (T w)
  have hnorm := le_antisymm upper (lower.trans cs)
  have hreal := le_antisymm (cs.trans upper) lower
  have habs : ‖inner ℂ w (T w)‖ = ‖T‖ := le_antisymm
    (by simpa [hw, hnorm] using norm_inner_le_norm w (T w) (𝕜 := ℂ))
    (lower.trans (Complex.re_le_norm _))
  have him := Complex.abs_re_eq_norm.mp (by rw [hreal, abs_of_nonneg (norm_nonneg _), habs])
  have hsat : inner ℂ w (T w) = (‖w‖ : ℂ) * ‖T w‖ := by
    rw [hw, hnorm]
    apply Complex.ext <;> simp [hreal, him]
  simpa [hw, hnorm] using ((inner_eq_norm_mul_iff (𝕜 := ℂ)).mp hsat).symm

-- French names kept as aliases (cited in the memoir and earlier documents).
alias integrale_strictement_positive := integral_pos
alias noyau_reel_positif := kernel_real_pos
alias transfert_non_nul := transfer_ne_zero
alias vide_positif := positive_vacuum

end Bastos.ARC.Etape12

#print axioms Bastos.ARC.Etape12.transfer_ne_zero
#print axioms Bastos.ARC.Etape12.positive_vacuum
