/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 14 du plan : à chaque tour, la torsion coûte quelque chose. λ₁/λ₀ < 1 à maille et
  volume fixés. Première pièce de la poutre PasGardeNorm.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Argument.
  14a. Le vide est strictement positif : Ω = λ₀⁻¹ Tr Ω, avec Ω ≥ 0 et non nul, et un noyau
       strictement positif (`weight_pos`, moyenné dans `heat`) ; donc Ω(x) > 0 presque partout.
  14b. Sur l'orthogonal de Ω (stable, `horsVide_stable`), Tr reste compact et autoadjoint.
       Sa norme y est atteinte par un vecteur propre v ⊥ Ω, de valeur μ, avec |μ| = cette norme
       (même chemin qu'à l'étape 11).
  14c. Si |μ| = λ₀ : par Perron (étape 12), |v| est aussi un vecteur propre de valeur λ₀, et
       l'égalité ‖⟨v, Tr v⟩‖ = ⟨|v|, Tr |v|⟩, avec un noyau strictement positif, force v à avoir
       une phase constante : v = c·|v|. Or ⟨Ω, |v|⟩ > 0 (Ω > 0, |v| ≥ 0 et non nul), ce qui
       contredit v ⊥ Ω. Donc |μ| < λ₀.
  14d. Donc la contraction normalisée sur le secteur hors vide vaut |μ|/λ₀ < 1.
-/
import Etape13

noncomputable section
namespace Bastos.ARC.Etape14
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

/-- 14a. Le vide construit est strictement positif presque partout. -/
theorem vide_strictement_positif {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (N p : ℕ) :
    ∀ᵐ x ∂(mu C N p), (0 : ℝ) < ((Bastos.ARC.Etape13.videConstruit C hb N p).omega x).re := by
  let V := Bastos.ARC.Etape13.videConstruit C hb N p
  let w := V.omega
  have hw := (Bastos.ARC.Etape12.vide_positif C N p (hb N p)).choose_spec.2.1
  change ∀ᵐ x ∂mu C N p, 0 ≤ (w x).re ∧ (w x).im = 0 at hw
  have hne : w ≠ 0 := by
    intro hz
    have h : ‖w‖ = 1 := V.omega_norm
    simp [hz] at h
  let X := Leaf g.core YM.timeAxis (C.side N p)
  let K : X → X → ℂ := heat YM.timeAxis (C.beta N p)
  have row (x : X) : 0 < (sortie C N p w x).re := by
    let f (y : X) := K x y * w y
    have hc := (heat_cont YM.timeAxis (G := g.core) (n := C.side N p)
      (C.beta N p)).comp (show Continuous (fun y : X => (x,y)) from continuous_const.prodMk continuous_id)
    change Continuous (K x) at hc
    obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
    have hi : Integrable f (mu C N p) := ((Lp.memLp w).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hB)
    have re_f (y : X) : (f y).re = ‖K x y‖ * (w y).re := by
      change (K x y * w y).re = _
      have hk : K x y = (‖K x y‖ : ℂ) := (noyau_reel_positif _ x y).1
      conv_lhs => rw [hk]
      simp [Complex.mul_re]
    have hf : 0 ≤ᵐ[mu C N p] fun y => (f y).re :=
      hw.mono fun y hy => by simpa only [Pi.zero_apply, re_f] using mul_nonneg (norm_nonneg (K x y)) hy.1
    change 0 < (∫ y, f y ∂mu C N p).re
    rw [← RCLike.re_to_complex, ← integral_re hi]
    refine lt_of_le_of_ne (integral_nonneg_of_ae hf) ?_
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae hf hi.re).mp hz.symm
    apply hne
    apply Lp.ext
    filter_upwards [he, hw, Lp.coeFn_zero ℂ 2 (mu C N p)] with y hy hwy hy0
    change (f y).re = 0 at hy
    rw [re_f y] at hy
    have hre := (mul_eq_zero.mp hy).resolve_left (noyau_reel_positif (C.beta N p) x y).2.ne'
    change w y = (0 : Etat C N p) y
    rw [hy0]
    exact Complex.ext hre hwy.2
  filter_upwards [V.eigen] with x hx
  have he := congrArg Complex.re hx
  change (sortie C N p w x).re = ((V.lambda0 : ℂ) * w x).re at he
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  exact pos_of_mul_pos_right (he ▸ row x) V.lambda0_pos.le

/-- L'égalité dans l'inégalité triangulaire intégrale impose une phase commune. -/
private theorem phase_integrale {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f : X → ℂ} (hi : Integrable f m)
    (he : ‖∫ y, f y ∂m‖ = ∫ y, ‖f y‖ ∂m) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ᵐ y ∂m, (a * f y).re = ‖f y‖ := by
  let z := ∫ y, f y ∂m
  obtain ⟨a, ha, haz⟩ : ∃ a : ℂ, ‖a‖ = 1 ∧ a * z = (‖z‖ : ℂ) := by
    by_cases hz : z = 0
    · exact ⟨1, norm_one, by simp [hz]⟩
    · refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
      simp [hz]
  refine ⟨a, ha, ?_⟩
  let d (y : X) := ‖f y‖ - (a * f y).re
  have hd : 0 ≤ᵐ[m] d := Eventually.of_forall fun y => sub_nonneg.mpr
    (by simpa [norm_mul, ha] using Complex.re_le_norm (a * f y))
  have hi' := (hi.const_mul a).re
  have hz : ∫ y, d y ∂m = 0 := by
    rw [show (∫ y, d y ∂m) = (∫ y, ‖f y‖ ∂m) - ∫ y, (a * f y).re ∂m from integral_sub hi.norm hi']
    have hr := integral_re (hi.const_mul a)
    change (∫ y, (a * f y).re ∂m) = (∫ y, a * f y ∂m).re at hr
    rw [hr, integral_const_mul, ← he]
    change ‖z‖ - (a * z).re = 0
    simp [haz]
  exact ((integral_eq_zero_iff_of_nonneg_ae hd (hi.norm.sub hi')).mp hz).mono
    fun y hy => (sub_eq_zero.mp hy).symm

private theorem norme_L2_stricte {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (f g : Lp ℂ 2 m) (hlt : ∀ᵐ x ∂m, ‖f x‖ < ‖g x‖) :
    ‖f‖ < ‖g‖ := by
  let q (h : Lp ℂ 2 m) (x : X) := (inner ℂ (h x) (h x)).re
  have hi (h : Lp ℂ 2 m) : Integrable (q h) m := (L2.integrable_inner (𝕜 := ℂ) h h).re
  have val (h : Lp ℂ 2 m) : (∫ x, q h x ∂m) = ‖h‖ ^ 2 := by
    change (∫ x, RCLike.re (inner ℂ (h x) (h x)) ∂m) = _
    rw [integral_re (L2.integrable_inner (𝕜 := ℂ) h h), ← L2.inner_def, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hpos : 0 < ∫ x, q g x - q f x ∂m := by
    apply integrale_strictement_positive ((hi g).sub (hi f))
    filter_upwards [hlt] with x hx
    simpa [q, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg (f x)]) hx)
  rw [integral_sub (hi g) (hi f), val, val] at hpos
  nlinarith [norm_nonneg f, norm_nonneg g]

/-- Un état non nul orthogonal au vide perd strictement en norme par rapport à son module. -/
private theorem norme_stricte_hors_vide {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (N p : ℕ) (u : Etat C N p) (hu : u ≠ 0)
    (ho : horsVide (Bastos.ARC.Etape13.videConstruit C hb) N p u) :
    ‖Bastos.ARC.Etape7.Tr C N p (hb N p) u‖ < ‖Bastos.ARC.Etape7.Tr C N p (hb N p)‖ * ‖u‖ := by
  let V := Bastos.ARC.Etape13.videConstruit C hb N p
  let Ω := V.omega
  let T := Bastos.ARC.Etape7.Tr C N p (hb N p)
  let m := mu C N p
  let X := Leaf g.core YM.timeAxis (C.side N p)
  let K : X → X → ℂ := heat YM.timeAxis (C.beta N p)
  change inner ℂ Ω u = 0 at ho
  have hΩ := (Bastos.ARC.Etape12.vide_positif C N p (hb N p)).choose_spec.2.1
  change ∀ᵐ x ∂m, 0 ≤ (Ω x).re ∧ (Ω x).im = 0 at hΩ
  have hΩpos : ∀ᵐ x ∂m, 0 < (Ω x).re := vide_strictement_positif C hb N p
  have no_phase (a : ℂ) (hphase : ∀ᵐ y ∂m, (a * u y).re = ‖u y‖) : False := by
    let v := a • u
    let d (x : X) := (inner ℂ (Ω x) (v x)).re
    have hd : ∀ᵐ x ∂m, d x = (Ω x).re * ‖u x‖ := by
      filter_upwards [hΩ, hphase, Lp.coeFn_smul a u] with x hΩx hx hv
      change v x = a * u x at hv
      change (inner ℂ (Ω x) (v x)).re = _
      rw [RCLike.inner_apply', hv, Complex.mul_re, Complex.conj_re, Complex.conj_im, hΩx.2, hx]
      ring
    have hn : 0 ≤ᵐ[m] d := by
      filter_upwards [hd, hΩpos] with x hx hp
      exact hx.symm ▸ mul_nonneg hp.le (norm_nonneg _)
    have hd0 : ∫ x, d x ∂m = 0 := by
      change (∫ x, RCLike.re (inner ℂ (Ω x) (v x)) ∂m) = _
      rw [integral_re (L2.integrable_inner (𝕜 := ℂ) Ω v), ← L2.inner_def]
      simp [v, inner_smul_right, ho]
    have he := (integral_eq_zero_iff_of_nonneg_ae hn
      (L2.integrable_inner (𝕜 := ℂ) Ω v).re).mp hd0
    apply hu
    apply Lp.ext
    filter_upwards [he, hd, hΩpos, Lp.coeFn_zero ℂ 2 m] with x hz hx hp hz'
    change d x = 0 at hz
    rw [hx] at hz
    exact (norm_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne')).trans hz'.symm
  have hm : MemLp (fun x => (‖u x‖ : ℂ)) 2 m := (Lp.memLp u).norm.ofReal
  let w := hm.toLp _
  have hwrep : ∀ᵐ x ∂m, w x = (‖u x‖ : ℂ) := hm.coeFn_toLp
  have hw : ‖w‖ = ‖u‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (g := ⇑u) (by
      filter_upwards [hwrep] with x hx
      simp [hx] : ∀ᵐ x ∂m, ‖w x‖ = ‖u x‖)]
  have strict (x : X) : ‖sortie C N p u x‖ < ‖sortie C N p w x‖ := by
    let f (y : X) := K x y * u y
    have hc := (heat_cont YM.timeAxis (G := g.core) (n := C.side N p) (C.beta N p)).comp
      (show Continuous (fun y : X => (x,y)) from continuous_const.prodMk continuous_id)
    change Continuous (K x) at hc
    obtain ⟨B,hB⟩ := hc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
    have hi : Integrable f m := ((Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).bdd_mul
      hc.aestronglyMeasurable (Eventually.of_forall hB)
    have hk (y : X) : K x y = (‖K x y‖ : ℂ) := (noyau_reel_positif _ x y).1
    have row : sortie C N p w x = ((∫ y, ‖f y‖ ∂m : ℝ) : ℂ) := by
      change (∫ y, K x y * w y ∂m) = _
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hwrep] with y hy
      simp only [hy, f, norm_mul, Complex.ofReal_mul]
      exact congrArg (· * (‖u y‖ : ℂ)) (hk y)
    rw [row, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg (f y))]
    change ‖∫ y, f y ∂m‖ < _
    refine lt_of_le_of_ne (norm_integral_le_integral_norm _) ?_
    intro heq
    obtain ⟨a, _, ha⟩ := phase_integrale hi heq
    apply no_phase a
    filter_upwards [ha] with y hy
    change (a * (K x y * u y)).re = ‖K x y * u y‖ at hy
    rw [mul_left_comm, norm_mul] at hy
    conv_lhs at hy => rw [hk y]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hy
    exact mul_left_cancel₀ (noyau_reel_positif (C.beta N p) x y).2.ne' hy
  have hlt : ‖T u‖ < ‖T w‖ := norme_L2_stricte _ _ (by
    filter_upwards [Bastos.ARC.Etape7.Tr_apply C N p (hb N p) u, Bastos.ARC.Etape7.Tr_apply C N p (hb N p) w]
      with x hx hy
    change T u x = _ at hx
    change T w x = _ at hy
    rw [hx, hy]
    exact strict x)
  exact hlt.trans_le (by simpa only [hw] using T.le_opNorm w)

/-- 14b–d. À chaque tour et à chaque volume, la contraction normalisée hors du vide est
    strictement plus petite que 1 : la torsion coûte quelque chose, jamais zéro. -/
theorem torsion_coute_a_chaque_tour {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (N p : ℕ) :
    contractionNorm (Bastos.ARC.Etape13.videConstruit C hb) N p < 1 := by
  let V := Bastos.ARC.Etape13.videConstruit C hb
  let Ω := (V N p).omega
  let T := Bastos.ARC.Etape7.Tr C N p (hb N p)
  have hr : 0 < ‖T‖ := (V N p).lambda0_pos
  have homega : T Ω = (‖T‖ : ℂ) • Ω :=
    (Bastos.ARC.Etape12.vide_positif C N p (hb N p)).choose_spec.2.2
  have hsym := (Bastos.ARC.Etape7.Tr_autoadjoint C N p (hb N p)).isSymmetric
  let H := (innerSL ℂ Ω).ker
  have hclosed : IsClosed (H : Set (Etat C N p)) := (innerSL ℂ Ω).isClosed_ker
  letI : CompleteSpace H := hclosed.completeSpace_coe
  have stable : ∀ f ∈ H, T f ∈ H := by
    intro f hf
    change inner ℂ Ω f = 0 at hf
    change inner ℂ Ω (T f) = 0
    have he : inner ℂ (T Ω) f = inner ℂ Ω (T f) := hsym Ω f
    rw [← he, homega, inner_smul_left, hf, mul_zero]
  let S : H →L[ℂ] H := T.restrict stable
  have bound : ‖S‖ ≤ ‖T‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f =>
    T.le_opNorm (f : Etat C N p)
  have gap : ‖S‖ < ‖T‖ := by
    refine lt_of_le_of_ne bound ?_
    intro heq
    have hS : S ≠ 0 := norm_pos_iff.mp (heq ▸ hr)
    letI : Nontrivial (H →L[ℂ] H) := ⟨⟨S, 0, hS⟩⟩
    have hs : IsSelfAdjoint S := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (fun x y => hsym (x : Etat C N p) (y : Etat C N p))
    have hc : IsCompactOperator S := IsCompactOperator.restrict (f := T.toLinearMap)
      (Bastos.ARC.Etape10b.transfert_compact C N p (hb N p)) stable hclosed
    obtain ⟨lam, hspec, hrad⟩ := spectrum.exists_nnnorm_eq_spectralRadius S
    rw [S.spectralRadius_eq_nnnorm hs] at hrad
    have hlam : ‖lam‖ = ‖T‖ :=
      (congrArg NNReal.toReal (ENNReal.coe_injective hrad)).trans heq
    have hlam0 : lam ≠ 0 := norm_pos_iff.mp (hlam.symm ▸ hr)
    obtain ⟨v, hv⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hlam0).mpr hspec).exists_hasEigenvector
    have hne : (v : Etat C N p) ≠ 0 := fun hz => hv.2 (Subtype.ext hz)
    have heigen : T (v : Etat C N p) = lam • (v : Etat C N p) :=
      congrArg (fun x : H => (x : Etat C N p)) hv.apply_eq_smul
    have hlt := norme_stricte_hors_vide C hb N p (v : Etat C N p) hne v.property
    change ‖T (v : Etat C N p)‖ < ‖T‖ * ‖(v : Etat C N p)‖ at hlt
    rw [heigen, norm_smul, hlam] at hlt
    exact (lt_irrefl _) hlt
  let c := ‖S‖ / ‖T‖
  have hc : c < 1 := (div_lt_one hr).mpr gap
  have hc0 : 0 ≤ c := div_nonneg (norm_nonneg _) hr.le
  apply lt_of_le_of_lt (b := ENNReal.ofReal c) _ (ENNReal.ofReal_lt_one.mpr hc)
  unfold contractionNorm
  refine iSup_le fun f => iSup_le fun hf => ?_
  apply (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl (by finiteness))).mpr
  let a := ((‖T‖ : ℝ) : ℂ)⁻¹
  have hrep : ⇑(a • T f) =ᵐ[mu C N p] sortieNorm V N p f := by
    filter_upwards [Lp.coeFn_smul a (T f), Bastos.ARC.Etape7.Tr_apply C N p (hb N p) f] with x hx hy
    change (a • T f) x = a * T f x at hx
    change T f x = _ at hy
    exact hx.trans (congrArg (a * ·) hy)
  rw [← eLpNorm_congr_ae hrep, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm f,
    ← ENNReal.ofReal_mul hc0]
  apply ENNReal.ofReal_le_ofReal
  have hfS : ‖T f‖ ≤ ‖S‖ * ‖f‖ := S.le_opNorm (⟨f, hf⟩ : H)
  rw [norm_smul]
  have ha : ‖a‖ = ‖T‖⁻¹ := by simp [a]
  rw [ha]
  calc
    _ ≤ ‖T‖⁻¹ * (‖S‖ * ‖f‖) := mul_le_mul_of_nonneg_left hfS (inv_nonneg.mpr hr.le)
    _ = c * ‖f‖ := by dsimp [c]; ring

end Bastos.ARC.Etape14

#print axioms Bastos.ARC.Etape14.vide_strictement_positif
#print axioms Bastos.ARC.Etape14.torsion_coute_a_chaque_tour
