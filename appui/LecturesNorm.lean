/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Spectral readings on the normalised transfer.
  ARC corpus, Filipe Bastos, 3 December 2026, CC BY 4.0.
  The lattice readings are controlled by the initial norm.
  Their identification with the reconstructed readings is the hypothesis ReadingsNorm.
-/
import PasNorm
import ARC_Pont_spectral
import ARC_Resolution_Directe

noncomputable section

namespace Bastos.ARC.V4

open YangMills MeasureTheory Filter
open YangMills.ARC.Direct
open scoped Topology ENNReal

variable {g : GaugeGroup} {C : YM.Family g.core}
  {H : HilbertSpace} {L : FieldLabels}

/-- An orbit of the normalised transfer, in the sector off the vacuum.
    The initial orthogonality propagates to every iterate by self-adjointness. -/
structure OrbitNorm (C : YM.Family g.core)
    (V : ∀ N p, TransferVacuum C N p) (N p : ℕ) where
  f : ℕ → States C N p
  off_vacuum_initial : offVacuum V N p (f 0)
  next : ∀ k, (f (k + 1) : _ → ℂ) =ᵐ[mu C N p] outputNorm V N p (f k)

theorem OrbitNorm.off_vacuum {V : ∀ N p, TransferVacuum C N p} {N p : ℕ}
    (u : OrbitNorm C V N p) (k : ℕ) : offVacuum V N p (u.f k) := by
  induction k with
  | zero => exact u.off_vacuum_initial
  | succ k ih => exact offVacuum_stable V N p _ _ ih (u.next k)

def readingNorm {V : ∀ N p, TransferVacuum C N p} {N p : ℕ}
    (u : OrbitNorm C V N p) (d : ℝ) (k : ℕ) : ℝ :=
  (Real.exp (d * C.S.a N)) ^ k * ‖inner ℂ (u.f 0) (u.f k)‖

theorem readingNorm_bounded {V : ∀ N p, TransferVacuum C N p} {d : ℝ}
    (hd : StepGuardNorm V d) {N p : ℕ} (u : OrbitNorm C V N p) (k : ℕ) :
    readingNorm u d k ≤ ‖u.f 0‖ ^ 2 := by
  let b := Real.exp (d * C.S.a N)
  have hb : 0 < b := Real.exp_pos _
  have step (j : ℕ) : b * ‖u.f (j + 1)‖ ≤ ‖u.f j‖ := by
    have h := hd N p (u.f j) (u.off_vacuum j)
    rw [← eLpNorm_congr_ae (u.next j), ← Lp.enorm_def,
      ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)] at h
    have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    change ‖u.f (j + 1)‖ ≤ 1 / b * ‖u.f j‖ at hh
    rw [one_div, ← div_eq_inv_mul] at hh
    simpa only [mul_comm] using (le_div_iff₀ hb).mp hh
  have iter (j : ℕ) : b ^ j * ‖u.f j‖ ≤ ‖u.f 0‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (step j) (pow_nonneg hb.le _)).trans ih
  change b ^ k * ‖inner ℂ (u.f 0) (u.f k)‖ ≤ ‖u.f 0‖ ^ 2
  calc
    b ^ k * ‖inner ℂ (u.f 0) (u.f k)‖
        ≤ b ^ k * (‖u.f 0‖ * ‖u.f k‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (pow_nonneg hb.le _)
    _ = ‖u.f 0‖ * (b ^ k * ‖u.f k‖) := by ring
    _ ≤ ‖u.f 0‖ ^ 2 := by
          simpa [pow_two] using
            mul_le_mul_of_nonneg_left (iter k) (norm_nonneg (u.f 0))

/-- Identification to be proved on the reconstructed states,
    stated on the transfer normalised by the vacuum. -/
def ReadingsNorm (C : YM.Family g.core) (V : ∀ N p, TransferVacuum C N p)
    (T : WightmanTheory H L) (d : ℝ) : Prop :=
  ∃ D : Set H.carrier, Dense D ∧ ∀ v ∈ D, ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
    ∃ (o : ℕ → ℕ) (row : ℕ → ℝ) (u : ∀ N p, OrbitNorm C V N p)
      (k : ℕ → ℕ → ℕ),
      (∀ᶠ j in atTop, ∀ᶠ N in atTop, ‖(u N (o j)).f 0‖ ^ 2 ≤ K) ∧
      (∀ᶠ j in atTop, Tendsto (fun N => readingNorm (u N (o j)) d (k N (o j)))
        atTop (𝓝 (row (o j)))) ∧
      Tendsto (row ∘ o) atTop (𝓝 (weight (T.energyMomentum.diagonal v) d t))

theorem step_control_norm {V : ∀ N p, TransferVacuum C N p}
    (T : WightmanTheory H L) (h0 : T.W0) {d : ℝ}
    (h : StepGuardNorm V d) (ident : ReadingsNorm C V T d) :
    Control T d := by
  obtain ⟨D, hD, hv⟩ := ident
  refine ⟨D, hD, ?_⟩
  intro v hmem
  obtain ⟨K, hK, ht⟩ := hv v hmem
  refine ⟨T.energyMomentum.diagonal v, inferInstance,
    h0.spectralRepresentation v, K, hK, ?_⟩
  intro t ht0
  obtain ⟨o, row, u, k, hb, hm, ho⟩ := ht t ht0
  apply YangMills.ARC.bounded_limit
    (a := fun N p => readingNorm (u N p) d (k N p)) hm ho
  filter_upwards [hb] with j hj
  filter_upwards [hj] with N hN
  exact (readingNorm_bounded h (u N (o j)) (k N (o j))).trans hN

-- French names kept as aliases (cited in the memoir and earlier documents).
alias OrbiteNorm := OrbitNorm
alias lectureNorm := readingNorm
alias lectureNorm_bornee := readingNorm_bounded
alias LecturesNorm := ReadingsNorm
alias controle_du_pas_norm := step_control_norm

end Bastos.ARC.V4

#print axioms Bastos.ARC.V4.OrbitNorm.off_vacuum
#print axioms Bastos.ARC.V4.readingNorm_bounded
#print axioms Bastos.ARC.V4.step_control_norm
