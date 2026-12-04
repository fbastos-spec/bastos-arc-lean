/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
import PublicTheory
noncomputable section
namespace YangMills.ARC.Direct
open Set Filter MeasureTheory Topology
open scoped Topology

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

variable {H : HilbertSpace} {L : FieldLabels}

/-- Les mesures candidates viennent avec deux vérifications indépendantes :
leur fonction caractéristique et un contrôle des poids aux temps positifs. -/
theorem pont_spectral (T : WightmanTheory H L) (h0 : T.W0)
    (Δ : ℝ) (D : Set H.carrier) (dense : Dense D)
    (candidate : ∀ v ∈ D, ∃ μ : Measure Spacetime, IsFiniteMeasure μ ∧
      (∀ x, charFun μ x = inner ℂ v (T.translations.operator x v)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → poids μ Δ t ≤ K) :
    T.energyMomentum.projection (bande Δ) = 0 := by
  let P := T.energyMomentum.projection (bande Δ)
  have form : Set.EqOn (fun v => inner ℂ v (P v)) (fun _ => (0:ℂ)) D := by
    intro v hv
    obtain ⟨μ, finite, hc, K, hK, ht⟩ := candidate v hv
    letI : IsFiniteMeasure μ := finite
    have hμ : T.energyMomentum.diagonal v = μ :=
      Measure.ext_of_charFun (funext fun x =>
        (h0.spectralRepresentation v x).trans (hc x).symm)
    have id := T.energyMomentum.diagonalIdentity (bande_ouverte Δ).measurableSet v
    rw [hμ, measureReal_def, bande_nulle_de_poids_borne μ Δ K hK ht] at id
    simpa [P] using id.symm
  have allStates := form.closure (continuous_id.inner P.continuous) continuous_const
  have lin : P.toLinearMap = 0 := (inner_map_self_eq_zero P.toLinearMap).mp
    (fun v => inner_eq_zero_symm.mp (allStates (dense v)))
  ext v
  exact LinearMap.congr_fun lin v


def Controle (T : WightmanTheory H L) (Δ : ℝ) : Prop :=
  ∃ D : Set H.carrier, Dense D ∧ ∀ v ∈ D,
    ∃ μ : Measure Spacetime, IsFiniteMeasure μ ∧
      (∀ x, charFun μ x = inner ℂ v (T.translations.operator x v)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → poids μ Δ t ≤ K

def Gap (T : WightmanTheory H L) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ T.energyMomentum.projection (bande Δ) = 0

theorem gap_du_controle (T : WightmanTheory H L) (h0 : T.W0) {Δ : ℝ}
    (hp : 0 < Δ) (hc : Controle T Δ) : Gap T := by
  obtain ⟨D, hd, h⟩ := hc
  exact ⟨Δ, hp, pont_spectral T h0 Δ D hd h⟩

#print axioms pont_spectral
#print axioms gap_du_controle
end YangMills.ARC.Direct
