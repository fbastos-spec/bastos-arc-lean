/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
import PublicTheory
noncomputable section
namespace YangMills.ARC.Direct
open Set Filter MeasureTheory Topology
open scoped Topology

def band (Δ : ℝ) : Set Spacetime := {p | 0 < time p ∧ time p < Δ}

private theorem timeContinuous : Continuous time := PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis

theorem band_open (Δ : ℝ) : IsOpen (band Δ) :=
  isOpen_Ioo.preimage timeContinuous

/-- The vacuum is excluded directly by the integration domain. -/
def weight (μ : Measure Spacetime) (Δ t : ℝ) : ℝ :=
  ∫ p in {p : Spacetime | 0 < time p}, Real.exp (Δ*t) / Real.exp (time p*t) ∂μ

theorem band_null_of_bounded_weight (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (Δ K : ℝ) (hK : 0 ≤ K) (h : ∀ t : ℝ, 0 ≤ t → weight μ Δ t ≤ K) :
    μ (band Δ) = 0 := by
  let S : Set Spacetime := {p | 0 < time p}
  have hS : MeasurableSet S := (isOpen_Ioi.preimage timeContinuous).measurableSet
  have nullBelow (e : ℝ) (he : e < Δ) : μ (band e) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    by_contra hm
    let m := μ.real (band e)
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
    have sub : band e ⊆ S := fun p hp => hp.1
    have lower : m * Real.exp (d*t) ≤ ∫ p in band e, f p ∂μ := by
      apply setIntegral_ge_of_const_le (band_open e).measurableSet (measure_ne_top _ _) _ (hi.mono_set sub)
      intro p hp
      change Real.exp (d*t) ≤ Real.exp (Δ*t) / Real.exp (time p*t)
      rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
      have u := mul_le_mul_of_nonneg_right hp.2.le ht
      dsimp [d]
      linarith
    have upper : (∫ p in band e, f p ∂μ) ≤ weight μ Δ t :=
      setIntegral_mono_set hi (.of_forall fun _ => (div_pos (Real.exp_pos _) (Real.exp_pos _)).le)
        (.of_forall sub)
    have bound := lower.trans (upper.trans (h t ht))
    have hh := Real.add_one_le_exp (d*t)
    have ht' : d*t = K/m + 1 := by dsimp [t]; field_simp
    rw [ht'] at hh bound
    have eq : m*(K/m) = K := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh hpos.le]
  let Q := {q : ℚ // (q : ℝ) < Δ}
  apply measure_mono_null (t := ⋃ q : Q, band (q.val : ℝ)) _ (measure_iUnion_null fun q => nullBelow _ q.property)
  intro p hp
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hp.2
  exact mem_iUnion.mpr ⟨⟨q,hq'⟩, hp.1, hq⟩

variable {H : HilbertSpace} {L : FieldLabels}

/-- The candidate measures come with two independent checks:
their characteristic function and a control of the weights at positive times. -/
theorem spectral_bridge (T : WightmanTheory H L) (h0 : T.W0)
    (Δ : ℝ) (D : Set H.carrier) (dense : Dense D)
    (candidate : ∀ v ∈ D, ∃ μ : Measure Spacetime, IsFiniteMeasure μ ∧
      (∀ x, charFun μ x = inner ℂ v (T.translations.operator x v)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → weight μ Δ t ≤ K) :
    T.energyMomentum.projection (band Δ) = 0 := by
  let P := T.energyMomentum.projection (band Δ)
  have form : Set.EqOn (fun v => inner ℂ v (P v)) (fun _ => (0:ℂ)) D := by
    intro v hv
    obtain ⟨μ, finite, hc, K, hK, ht⟩ := candidate v hv
    letI : IsFiniteMeasure μ := finite
    have hμ : T.energyMomentum.diagonal v = μ :=
      Measure.ext_of_charFun (funext fun x =>
        (h0.spectralRepresentation v x).trans (hc x).symm)
    have id := T.energyMomentum.diagonalIdentity (band_open Δ).measurableSet v
    rw [hμ, measureReal_def, band_null_of_bounded_weight μ Δ K hK ht] at id
    simpa [P] using id.symm
  have allStates := form.closure (continuous_id.inner P.continuous) continuous_const
  have lin : P.toLinearMap = 0 := (inner_map_self_eq_zero P.toLinearMap).mp
    (fun v => inner_eq_zero_symm.mp (allStates (dense v)))
  ext v
  exact LinearMap.congr_fun lin v


def Control (T : WightmanTheory H L) (Δ : ℝ) : Prop :=
  ∃ D : Set H.carrier, Dense D ∧ ∀ v ∈ D,
    ∃ μ : Measure Spacetime, IsFiniteMeasure μ ∧
      (∀ x, charFun μ x = inner ℂ v (T.translations.operator x v)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → weight μ Δ t ≤ K

def Gap (T : WightmanTheory H L) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ T.energyMomentum.projection (band Δ) = 0

theorem gap_of_control (T : WightmanTheory H L) (h0 : T.W0) {Δ : ℝ}
    (hp : 0 < Δ) (hc : Control T Δ) : Gap T := by
  obtain ⟨D, hd, h⟩ := hc
  exact ⟨Δ, hp, spectral_bridge T h0 Δ D hd h⟩

#print axioms spectral_bridge
#print axioms gap_of_control
-- French names kept as aliases (cited in the memoir and earlier documents).
alias bande := band
alias bande_ouverte := band_open
alias poids := weight
alias bande_nulle_de_poids_borne := band_null_of_bounded_weight
alias pont_spectral := spectral_bridge
alias Controle := Control
alias gap_du_controle := gap_of_control

end YangMills.ARC.Direct
