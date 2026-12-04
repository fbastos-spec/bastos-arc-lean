/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Lectures spectrales sur le transfert normalisé.
  Corpus ARC, Filipe Bastos, 3 décembre 2026, CC BY 4.0.
  Les lectures sur réseau sont contrôlées par la norme initiale.
  Leur identification aux lectures reconstruites est l'hypothèse LecturesNorm.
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

/-- Une orbite du transfert normalisé, dans le secteur hors vide.
    L’orthogonalité initiale se propage à chaque itéré par autoadjonction. -/
structure OrbiteNorm (C : YM.Family g.core)
    (V : ∀ N p, VideTransfert C N p) (N p : ℕ) where
  f : ℕ → Etat C N p
  hors_vide_initial : horsVide V N p (f 0)
  suivant : ∀ k, (f (k + 1) : _ → ℂ) =ᵐ[mu C N p] sortieNorm V N p (f k)

theorem OrbiteNorm.hors_vide {V : ∀ N p, VideTransfert C N p} {N p : ℕ}
    (u : OrbiteNorm C V N p) (k : ℕ) : horsVide V N p (u.f k) := by
  induction k with
  | zero => exact u.hors_vide_initial
  | succ k ih => exact horsVide_stable V N p _ _ ih (u.suivant k)

def lectureNorm {V : ∀ N p, VideTransfert C N p} {N p : ℕ}
    (u : OrbiteNorm C V N p) (d : ℝ) (k : ℕ) : ℝ :=
  (Real.exp (d * C.S.a N)) ^ k * ‖inner ℂ (u.f 0) (u.f k)‖

theorem lectureNorm_bornee {V : ∀ N p, VideTransfert C N p} {d : ℝ}
    (hd : PasGardeNorm V d) {N p : ℕ} (u : OrbiteNorm C V N p) (k : ℕ) :
    lectureNorm u d k ≤ ‖u.f 0‖ ^ 2 := by
  let b := Real.exp (d * C.S.a N)
  have hb : 0 < b := Real.exp_pos _
  have step (j : ℕ) : b * ‖u.f (j + 1)‖ ≤ ‖u.f j‖ := by
    have h := hd N p (u.f j) (u.hors_vide j)
    rw [← eLpNorm_congr_ae (u.suivant j), ← Lp.enorm_def,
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

/-- Identification à démontrer sur les états reconstruits,
    formulée sur le transfert normalisé par le vide. -/
def LecturesNorm (C : YM.Family g.core) (V : ∀ N p, VideTransfert C N p)
    (T : WightmanTheory H L) (d : ℝ) : Prop :=
  ∃ D : Set H.carrier, Dense D ∧ ∀ v ∈ D, ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
    ∃ (o : ℕ → ℕ) (row : ℕ → ℝ) (u : ∀ N p, OrbiteNorm C V N p)
      (k : ℕ → ℕ → ℕ),
      (∀ᶠ j in atTop, ∀ᶠ N in atTop, ‖(u N (o j)).f 0‖ ^ 2 ≤ K) ∧
      (∀ᶠ j in atTop, Tendsto (fun N => lectureNorm (u N (o j)) d (k N (o j)))
        atTop (𝓝 (row (o j)))) ∧
      Tendsto (row ∘ o) atTop (𝓝 (poids (T.energyMomentum.diagonal v) d t))

theorem controle_du_pas_norm {V : ∀ N p, VideTransfert C N p}
    (T : WightmanTheory H L) (h0 : T.W0) {d : ℝ}
    (h : PasGardeNorm V d) (ident : LecturesNorm C V T d) :
    Controle T d := by
  obtain ⟨D, hD, hv⟩ := ident
  refine ⟨D, hD, ?_⟩
  intro v hmem
  obtain ⟨K, hK, ht⟩ := hv v hmem
  refine ⟨T.energyMomentum.diagonal v, inferInstance,
    h0.spectralRepresentation v, K, hK, ?_⟩
  intro t ht0
  obtain ⟨o, row, u, k, hb, hm, ho⟩ := ht t ht0
  apply YangMills.ARC.limite_borne
    (a := fun N p => lectureNorm (u N p) d (k N p)) hm ho
  filter_upwards [hb] with j hj
  filter_upwards [hj] with N hN
  exact (lectureNorm_bornee h (u N (o j)) (k N (o j))).trans hN

end Bastos.ARC.V4

#print axioms Bastos.ARC.V4.OrbiteNorm.hors_vide
#print axioms Bastos.ARC.V4.lectureNorm_bornee
#print axioms Bastos.ARC.V4.controle_du_pas_norm
