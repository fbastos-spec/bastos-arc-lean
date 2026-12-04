/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
import ChallengeSpec

/-! Travail avec le corpus de Filipe Bastos. L'estimation uniforme sur les
états de la théorie est une hypothèse explicite des implications ci-dessous. -/
noncomputable section
namespace YangMills.ARC
open Set Filter MeasureTheory Topology
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g}

def coupling (C : WilsonFamily g) (N p : ℕ) := C.beta N p

def scaleLambda (C : WilsonFamily g) (s : ℝ) (N p : ℕ) :=
  (C.mesh N * Real.exp (coupling C N p / s))⁻¹

theorem retour_horloge (s a L β : ℝ) (hs : 0 < s) (hL : 0 < L) :
    ((a / L) * Real.exp ((β + s * Real.log L) / s))⁻¹ = (a * Real.exp (β / s))⁻¹ := by
  rw [add_div, mul_div_cancel_left₀ _ hs.ne', Real.exp_add, Real.exp_log hL]
  congr 1
  field_simp

/-- Autorise un facteur de bloc différent à chaque tour. -/
theorem lambda_au_pas (s L : ℝ) (N p : ℕ) (hs : 0 < s) (hL : 0 < L)
    (ha : C.mesh (N+1) = C.mesh N / L)
    (hb : coupling C (N+1) p = coupling C N p + s * Real.log L) :
    scaleLambda C s (N+1) p = scaleLambda C s N p := by
  unfold scaleLambda
  rw [ha, hb]
  exact retour_horloge _ _ _ _ hs hL

def bande (Δ : ℝ) : Set Spacetime := {p | 0 < time p ∧ time p < Δ}

private theorem timeContinuous : Continuous time := PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis

theorem bande_ouverte (Δ : ℝ) : IsOpen (bande Δ) :=
  isOpen_Ioo.preimage timeContinuous

/-- Le vide est exclu directement par le domaine d'intégration. -/
def poids (μ : Measure Spacetime) (Δ t : ℝ) : ℝ :=
  ∫ p in {p : Spacetime | 0 < time p}, Real.exp (Δ*t) / Real.exp (time p*t) ∂μ

theorem bande_nulle_de_poids_borne (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (Δ K : ℝ) (hK : 0 ≤ K) (h : ∀ t : ℝ, 0 ≤ t → poids μ Δ t ≤ K) :
    μ (bande Δ) = 0 := by
  let S : Set Spacetime := {p | 0 < time p}
  have hS : MeasurableSet S := (isOpen_Ioi.preimage timeContinuous).measurableSet
  have nullBelow (e : ℝ) (he : e < Δ) : μ (bande e) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    by_contra hm
    let m := μ.real (bande e)
    have hpos : 0 < m := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm)
    let d := Δ - e
    have hd : 0 < d := sub_pos.mpr he
    let t := (K/m + 1) / d
    have ht : 0 ≤ t := div_nonneg (by positivity) hd.le
    let f := fun p : Spacetime => Real.exp (Δ*t) / Real.exp (time p*t)
    have hi : IntegrableOn f S μ := by
      apply (integrable_const (μ := μ.restrict S) (Real.exp (Δ*t))).mono'
      · exact ((continuous_const.div ((timeContinuous.mul continuous_const).rexp)
          (fun _ => Real.exp_ne_zero _)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem hS] with p hp
        have hu : 1 ≤ Real.exp (time p*t) := Real.one_le_exp (mul_nonneg (le_of_lt hp) ht)
        simpa [f, Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (Real.exp_pos _))]
          using (div_le_self (Real.exp_nonneg (Δ*t)) hu)
    have sub : bande e ⊆ S := fun p hp => hp.1
    have lower : m * Real.exp (d*t) ≤ ∫ p in bande e, f p ∂μ := by
      apply setIntegral_ge_of_const_le (bande_ouverte e).measurableSet (measure_ne_top _ _) _ (hi.mono_set sub)
      intro p hp
      change Real.exp (d*t) ≤ Real.exp (Δ*t) / Real.exp (time p*t)
      rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
      have u := mul_le_mul_of_nonneg_right hp.2.le ht
      dsimp [d]
      linarith
    have upper : (∫ p in bande e, f p ∂μ) ≤ poids μ Δ t :=
      setIntegral_mono_set hi (.of_forall fun _ => (div_pos (Real.exp_pos _) (Real.exp_pos _)).le)
        (.of_forall sub)
    have bound := lower.trans (upper.trans (h t ht))
    have hh := Real.add_one_le_exp (d*t)
    have ht' : d*t = K/m + 1 := by dsimp [t]; field_simp
    rw [ht'] at hh bound
    have eq : m*(K/m) = K := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh hpos.le]
  let Q := {q : ℚ // (q : ℝ) < Δ}
  apply measure_mono_null (t := ⋃ q : Q, bande (q.val : ℝ)) _ (measure_iUnion_null fun q => nullBelow _ q.property)
  intro p hp
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hp.2
  exact mem_iUnion.mpr ⟨⟨q,hq'⟩, hp.1, hq⟩

/-- Les mesures candidates viennent avec deux vérifications indépendantes :
leur fonction caractéristique et un contrôle des poids aux temps positifs. -/
theorem pont_spectral {o : ℕ → ℕ} (T : Hierarchy C) (hT : T.Properties o)
    (Δ : ℝ) (hΔ : 0 < Δ) (D : Set T.H.carrier) (dense : Dense D)
    (candidate : ∀ v ∈ D, ∃ μ : Measure Spacetime, IsFiniteMeasure μ ∧
      (∀ x, charFun μ x = inner ℂ v (T.theory.translations.operator x v)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → poids μ Δ t ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ T.theory.energyMomentum.projection (bande δ) = 0 := by
  refine ⟨Δ, hΔ, ?_⟩
  let P := T.theory.energyMomentum.projection (bande Δ)
  have form : Set.EqOn (fun v => inner ℂ v (P v)) (fun _ => (0:ℂ)) D := by
    intro v hv
    obtain ⟨μ, finite, hc, K, hK, ht⟩ := candidate v hv
    letI : IsFiniteMeasure μ := finite
    have hμ : T.theory.energyMomentum.diagonal v = μ :=
      Measure.ext_of_charFun (funext fun x =>
        (hT.reconstruction.axioms.w0.spectralRepresentation v x).trans (hc x).symm)
    have id := T.theory.energyMomentum.diagonalIdentity (bande_ouverte Δ).measurableSet v
    rw [hμ, measureReal_def, bande_nulle_de_poids_borne μ Δ K hK ht] at id
    simpa [P] using id.symm
  have allStates := form.closure (continuous_id.inner P.continuous) continuous_const
  have lin : P.toLinearMap = 0 := (inner_map_self_eq_zero P.toLinearMap).mp
    (fun v => inner_eq_zero_symm.mp (allStates (dense v)))
  ext v
  exact LinearMap.congr_fun lin v

/-- Conservation d'une borne commune dans les deux limites successives.
L'application aux lectures spectrales de Wilson doit fournir les deux convergences. -/
theorem limite_borne {a : ℕ → ℕ → ℝ} {row : ℕ → ℝ} {order : ℕ → ℕ} {x K : ℝ}
    (mesh : ∀ᶠ k in atTop, Tendsto (fun N => a N (order k)) atTop (𝓝 (row (order k))))
    (volume : Tendsto (row ∘ order) atTop (𝓝 x))
    (bound : ∀ᶠ k in atTop, ∀ᶠ N in atTop, a N (order k) ≤ K) : x ≤ K := by
  apply le_of_tendsto volume
  filter_upwards [mesh, bound] with k hk hb
  exact le_of_tendsto hk hb

/-- Sur la théorie reconstruite, W1 fournit le domaine dense. Les lectures
finies, leur identification et leur contrôle sont les entrées à établir. -/
theorem pont_depuis_lectures {o : ℕ → ℕ} (T : Hierarchy C) (hT : T.Properties o)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (lecture : ∀ v ∈ (T.theory.fields.domain : Set T.H.carrier),
      ∃ (μ : Measure Spacetime), IsFiniteMeasure μ ∧
        (∀ x, charFun μ x = inner ℂ v (T.theory.translations.operator x v)) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
        ∃ (a : ℕ → ℕ → ℝ) (row : ℕ → ℝ),
          (∀ᶠ k in atTop, Tendsto (fun N => a N (o k)) atTop (𝓝 (row (o k)))) ∧
          Tendsto (row ∘ o) atTop (𝓝 (poids μ Δ t)) ∧
          (∀ᶠ k in atTop, ∀ᶠ N in atTop, a N (o k) ≤ K)) :
    ∃ δ : ℝ, 0 < δ ∧ T.theory.energyMomentum.projection (bande δ) = 0 := by
  apply pont_spectral T hT Δ hΔ _ hT.reconstruction.axioms.w1.domain.denseDomain
  intro v hv
  obtain ⟨μ, finite, hc, K, hK, h⟩ := lecture v hv
  refine ⟨μ, finite, hc, K, hK, fun t ht => ?_⟩
  obtain ⟨a, row, hm, ho, hb⟩ := h t ht
  exact limite_borne hm ho hb

#print axioms pont_depuis_lectures
#print axioms retour_horloge
#print axioms bande_nulle_de_poids_borne
#print axioms pont_spectral
#print axioms limite_borne
end YangMills.ARC
