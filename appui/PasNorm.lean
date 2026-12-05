/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step normalised by the vacuum of the transfer (λ₀, Ω).
  ARC corpus, Filipe Bastos, 3 December 2026, CC BY 4.0.
  The reflection of the weight gives the symmetry for every real coupling.
  Self-adjointness carries the orthogonality to the vacuum.
-/
import Pas

noncomputable section
namespace Bastos.ARC.V4
open YangMills YM.Slice MeasureTheory
open scoped ENNReal ComplexConjugate

variable {g : GaugeGroup}

/-- The vacuum of the raw transfer at fixed volume and spacing: the largest
    eigenvalue λ₀ > 0 and a normalised eigenvector Ω. -/
structure TransferVacuum (C : YM.Family g.core) (N p : ℕ) where
  lambda0 : ℝ
  lambda0_pos : 0 < lambda0
  omega : States C N p
  omega_norm : ‖omega‖ = 1
  eigen : (output C N p omega : _ → ℂ) =ᵐ[mu C N p] fun x => (lambda0 : ℂ) * omega x
  /-- λ₀ dominates: the norm of the raw transfer is at most λ₀.
      Without this field, V could carry any eigenvalue. -/
  dominates : ∀ f : States C N p,
    eLpNorm (output C N p f) 2 (mu C N p) ≤ ENNReal.ofReal lambda0 * ‖f‖ₑ

/-- Transfer normalised by the eigenvalue of the vacuum: T̃ = T / λ₀. -/
def outputNorm {C : YM.Family g.core} (V : ∀ N p, TransferVacuum C N p)
    (N p : ℕ) (f : States C N p) :=
  fun x => ((V N p).lambda0 : ℂ)⁻¹ * output C N p f x

/-- Sector off the vacuum: orthogonality to Ω (replaces `centre` as soon as β > 0). -/
def offVacuum {C : YM.Family g.core} (V : ∀ N p, TransferVacuum C N p)
    (N p : ℕ) (f : States C N p) : Prop :=
  inner ℂ (V N p).omega f = 0

/-- Normalised contraction on the sector off the vacuum: λ₁ / λ₀. -/
def contractionNorm {C : YM.Family g.core} (V : ∀ N p, TransferVacuum C N p)
    (N p : ℕ) : ℝ≥0∞ :=
  ⨆ (f : States C N p) (_ : offVacuum V N p f),
    eLpNorm (outputNorm V N p f) 2 (mu C N p) / ‖f‖ₑ

/-- Step guard on the normalised transfer. -/
def StepGuardNorm {C : YM.Family g.core} (V : ∀ N p, TransferVacuum C N p)
    (d : ℝ) : Prop :=
  ∀ N p (f : States C N p), offVacuum V N p f →
    eLpNorm (outputNorm V N p f) 2 (mu C N p) ≤
      ENNReal.ofReal (1 / Real.exp (d * C.S.a N)) * ‖f‖ₑ

theorem stepGuardNorm_iff {C : YM.Family g.core}
    (V : ∀ N p, TransferVacuum C N p) (d : ℝ) :
    StepGuardNorm V d ↔
      ∀ N p, contractionNorm V N p ≤ ENNReal.ofReal (1 / Real.exp (d * C.S.a N)) := by
  unfold StepGuardNorm contractionNorm
  simp only [iSup_le_iff]
  constructor <;> intro h N p f hf
  · exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl (by finiteness))).mpr (h N p f hf)
  · exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl (by finiteness))).mp (h N p f hf)

/-- The reflection of the weight, Haar invariance under inversion and Fubini
    give self-adjointness on the L² representatives. -/
theorem output_selfAdjoint {C : YM.Family g.core} (N p : ℕ) (f h : States C N p)
    (Tf Th : States C N p)
    (hTf : (Tf : _ → ℂ) =ᵐ[mu C N p] output C N p f)
    (hTh : (Th : _ → ℂ) =ᵐ[mu C N p] output C N p h) :
    inner ℂ h Tf = inner ℂ Th f := by
  let X := YM.Slice.Leaf g.core YM.timeAxis (C.side N p)
  let m := mu C N p
  let K : X → X → ℂ := heat YM.timeAxis (C.beta N p)
  have hc : Continuous (fun z : X × X => K z.1 z.2) := heat_cont _ _
  have herm (x y : X) : conj (K y x) = K x y := by
    let ν := threads (C.side N p) g.core YM.timeAxis
    change conj (∫ u, (weight YM.timeAxis (C.beta N p) y x u : ℂ) ∂ν) = _
    rw [← integral_conj]
    simp only [Complex.conj_ofReal]
    letI : ν.IsInvInvariant := by
      dsimp [ν, threads]
      infer_instance
    rw [← integral_inv_eq_self (fun u => (weight YM.timeAxis (C.beta N p) y x u : ℂ)) ν]
    simp only [weight_reflect]
    rfl
  obtain ⟨B,hB⟩ := hc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  have ih : Integrable (fun x : X => conj (h x)) m := by
    apply ((Lp.memLp h).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm.mono'
    · exact Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)
    · filter_upwards with x
      simp
  have ff : Integrable (f : X → ℂ) m := (Lp.memLp f).integrable (by norm_num)
  have hi := (ih.mul_prod ff).bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  let F (x y : X) : ℂ := K x y * (conj (h x) * f y)
  change Integrable (Function.uncurry F) (m.prod m) at hi
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, ∫ y, F x y ∂m ∂m := by
      apply integral_congr_ae
      filter_upwards [hTf] with x hx
      rw [RCLike.inner_apply', hx]
      change conj (h x) * (∫ y, K x y * f y ∂m) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [F]
      ring
    _ = ∫ y, ∫ x, F x y ∂m ∂m := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hTh] with y hy
      rw [RCLike.inner_apply',hy]
      change _ = conj (∫ x, K y x * h x ∂m) * f y
      rw [← integral_conj, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      simp only [F, map_mul, herm]
      ring

/-- The sector off the vacuum is stable under the normalised transfer.
    Argument: ⟨Ω, T̃ f⟩ = λ₀⁻¹ ⟨Ω, T f⟩ = λ₀⁻¹ ⟨T Ω, f⟩ = λ₀⁻¹ λ₀ ⟨Ω, f⟩ = 0,
    by `output_selfAdjoint`, `eigen` (λ₀ real) and `hf`. -/
theorem offVacuum_stable {C : YM.Family g.core}
    (V : ∀ N p, TransferVacuum C N p) (N p : ℕ)
    (f g_next : States C N p)
    (hf : offVacuum V N p f)
    (hnext : (g_next : _ → ℂ) =ᵐ[mu C N p] outputNorm V N p f) :
    offVacuum V N p g_next := by
  let c : ℂ := (V N p).lambda0
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (V N p).lambda0_pos.ne'
  have ht : ⇑(c • g_next) =ᵐ[mu C N p] output C N p f := by
    filter_upwards [Lp.coeFn_smul c g_next, hnext] with x hx he
    change (c • g_next) x = c * g_next x at hx
    change g_next x = c⁻¹ * output C N p f x at he
    rw [hx, he, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have ho : ⇑(c • (V N p).omega) =ᵐ[mu C N p] output C N p (V N p).omega := by
    exact (Lp.coeFn_smul c (V N p).omega).trans (V N p).eigen.symm
  have eqn := output_selfAdjoint N p f (V N p).omega _ _ ht ho
  change inner ℂ (V N p).omega f = 0 at hf
  rw [inner_smul_right, inner_smul_left, hf, mul_zero] at eqn
  exact (mul_eq_zero.mp eqn).resolve_left hc

#print axioms output_selfAdjoint
#print axioms offVacuum_stable
#print axioms stepGuardNorm_iff
-- French names kept as aliases (cited in the memoir and earlier documents).
alias VideTransfert := TransferVacuum
alias sortieNorm := outputNorm
alias horsVide := offVacuum
alias PasGardeNorm := StepGuardNorm
alias pasGardeNorm_iff := stepGuardNorm_iff
alias sortie_autoadjoint := output_selfAdjoint
alias horsVide_stable := offVacuum_stable

end Bastos.ARC.V4
