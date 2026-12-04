/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 12 du plan : le vide positif (Perron), et le transfert n'est pas nul.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Argument de 12a. Le noyau est strictement positif : `weight_pos` (Hamilton.lean), moyenné
  dans `heat`. Pour la fonction constante 1 : ⟨1, Tr 1⟩ = ∫∫ heat x y dμ dμ > 0. Donc Tr ≠ 0.

  Argument de 12b (Perron, écrit par Sol en v5).
  Soit u unitaire, Tr u = λ u, ‖λ‖ = ‖Tr‖ (étape 11). On pose w = |u|, le module point par
  point, vu dans L² ; on a ‖w‖ = ‖u‖ = 1.
  1. ‖Tr‖ = ‖⟨u, Tr u⟩‖ ≤ ⟨w, Tr w⟩, car le noyau est positif point par point :
     |∫∫ conj(u x) K(x,y) u(y)| ≤ ∫∫ |u x| K(x,y) |u y|.
  2. ⟨w, Tr w⟩ ≤ ‖w‖ · ‖Tr w‖ ≤ ‖Tr‖ (Cauchy-Schwarz, puis la norme d'opérateur).
  3. Toutes les inégalités sont des égalités. L'égalité dans Cauchy-Schwarz, avec ‖w‖ = 1 et
     ⟨w, Tr w⟩ = ‖Tr w‖, donne Tr w = ‖Tr‖ · w.
  Le vide Ω := w, de valeur λ₀ := ‖Tr‖ > 0, est positif point par point.
-/
import Etape11

noncomputable section
namespace Bastos.ARC.Etape12
open YangMills MeasureTheory Bastos.ARC.V4

open YM.Slice Filter
open scoped ENNReal ComplexConjugate

private theorem integrale_strictement_positive {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] {f : X → ℝ} (hi : Integrable f m)
    (hp : ∀ᵐ x ∂m, 0 < f x) : 0 < ∫ x, f x ∂m := by
  have hn : 0 ≤ᵐ[m] f := hp.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  obtain ⟨x, hx, hx'⟩ := (hp.and he).exists
  exact hx.ne' hx'

private theorem noyau_reel_positif {G : YM.Gauge} {n : YM.Lattice.Side} {a : YM.Axis}
    (β : ℝ) (x y : Leaf G a n) : heat a β x y = (‖heat a β x y‖ : ℂ) ∧
      0 < ‖heat a β x y‖ := by
  let b := ∫ u, weight a β x y u ∂(threads n G a)
  have hc :=
    (weight_cont a (G := G) (n := n) β).comp
      (show Continuous (fun u : Thread G a n => (x, y, u)) from by fun_prop)
  have hp : 0 < b := integrale_strictement_positive
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall (weight_pos a β x y))
  have hK : heat a β x y = (b : ℂ) := integral_complex_ofReal
  rw [hK, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  exact ⟨rfl, hp⟩

/-- 12a. Le transfert n'est pas nul : son noyau est strictement positif. -/
theorem transfert_non_nul {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p) : Bastos.ARC.Etape7.Tr C N p hb ≠ 0 := by
  let m := mu C N p
  let X := Leaf g.core YM.timeAxis (C.side N p)
  let K : X → X → ℂ := heat YM.timeAxis (C.beta N p)
  let e : Etat C N p := Lp.const 2 m (1 : ℂ)
  let T := Bastos.ARC.Etape7.Tr C N p hb
  have he : ∀ᵐ x ∂m, e x = 1 := Lp.coeFn_const ..
  have row (x : X) : sortie C N p e x = ((∫ y, ‖K x y‖ ∂m : ℝ) : ℂ) := by
    change (∫ y, K x y * e y ∂m) = _
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy, mul_one]
    exact (noyau_reel_positif _ x y).1
  have hp (x : X) : 0 < ∫ y, ‖K x y‖ ∂m := by
    have hc := (heat_cont YM.timeAxis (G := g.core) (n := C.side N p) (C.beta N p)).comp
      (show Continuous (fun y : X => (x,y)) from continuous_const.prodMk continuous_id)
    exact integrale_strictement_positive
      (hc.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun y => (noyau_reel_positif _ x y).2)
  have hinner : 0 < (inner ℂ e (T e)).re := by
    rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner (𝕜 := ℂ) e (T e))]
    apply integrale_strictement_positive (L2.integrable_inner (𝕜 := ℂ) e (T e)).re
    filter_upwards [he, Bastos.ARC.Etape7.Tr_apply C N p hb e] with x hx hTx
    change T e x = sortie C N p e x at hTx
    simpa only [RCLike.inner_apply', hx, hTx, row, map_one, one_mul, Complex.ofReal_re,
      RCLike.re_to_complex] using hp x
  intro hzero
  change T = 0 at hzero
  simp [hzero] at hinner

/-- 12b. Perron : il existe un vide positif, unitaire, de valeur propre exactement ‖Tr‖. -/
theorem vide_positif {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p) :
    ∃ w : Etat C N p, ‖w‖ = 1 ∧ (∀ᵐ x ∂(mu C N p), (0 : ℝ) ≤ (w x).re ∧ (w x).im = 0) ∧
      Bastos.ARC.Etape7.Tr C N p hb w = (‖Bastos.ARC.Etape7.Tr C N p hb‖ : ℂ) • w := by
  let m := mu C N p
  let X := Leaf g.core YM.timeAxis (C.side N p)
  let K : X → X → ℂ := heat YM.timeAxis (C.beta N p)
  let T := Bastos.ARC.Etape7.Tr C N p hb
  obtain ⟨lam, u, hu, hlam, heig⟩ :=
    Bastos.ARC.Etape11.vecteur_propre_extremal C N p hb (transfert_non_nul C N p hb)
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
  have row (x : X) : sortie C N p w x = (b x : ℂ) := by
    change (∫ y, K x y * w y ∂m) = _
    unfold b
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hwrep] with y hy
    rw [hy, norm_mul, Complex.ofReal_mul]
    exact congrArg (· * (‖u y‖ : ℂ)) (noyau_reel_positif _ x y).1
  have dom : ‖inner ℂ u (T u)‖ ≤ (inner ℂ w (T w)).re := by
    rw [L2.inner_def, L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner (𝕜 := ℂ) w (T w))]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (L2.integrable_inner (𝕜 := ℂ) u (T u)).norm
      (L2.integrable_inner (𝕜 := ℂ) w (T w)).re ?_)
    filter_upwards [hwrep, Bastos.ARC.Etape7.Tr_apply C N p hb u, Bastos.ARC.Etape7.Tr_apply C N p hb w]
      with x hx hTu hTw
    change T u x = sortie C N p u x at hTu
    change T w x = sortie C N p w x at hTw
    have hrow : ‖sortie C N p u x‖ ≤ b x := norm_integral_le_integral_norm _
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

end Bastos.ARC.Etape12

#print axioms Bastos.ARC.Etape12.transfert_non_nul
#print axioms Bastos.ARC.Etape12.vide_positif
