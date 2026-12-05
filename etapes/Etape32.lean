/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 32 of the plan: the closure at 9, their fourth axis, and their square.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Sources in the corpus: Fourier est un ARC (v0.6, 10 Nov. 2026), Th 2.1 (the rows
  ×1 to ×8 make 1 to 8 turns of the ring, ×9 is still) and É 1b.2 (the circle reread in the
  language of the line). The author, 3 December 2026: « the limit of 3D is 9, the closure ».

  What Lean shows, with no added hypothesis:
  1. On the ring of nine, harmonics 1 to 8 turn (`harmonic_turns`) and the
     ninth is still at every point (`ninth_still`). The closure is a 9 that
     does not move.
  2. Their time is the coordinate `Fin.last 3`, the axis placed after the three
     (`time_after_the_three`), and their band reads only that axis: two points with the same
     time are together inside or outside, whatever their three space
     coordinates (`band_reads_only_time`).
  3. Their spectral measure is a square: multiplying a state by a phase |c| = 1 does not
     change its measure (`phase_erased`). This is step 22 (the square drops the bit) on
     their own `EnergyMomentumMeasure`.
-/
import BastosARC
import Etape31

noncomputable section
namespace Bastos.ARC.Etape32
open YangMills YangMills.ARC.Direct MeasureTheory Complex
open scoped ComplexConjugate

/-! ### 1. The ring of nine: eight harmonics turn, the ninth is the closure -/

/-- The ninth harmonic is still: it equals 1 at every step of the ring. -/
theorem ninth_still (n : ℤ) :
    Complex.exp (2 * Real.pi * I * (9 * n) / 9) = 1 := by
  have h : 2 * Real.pi * I * (9 * n) / 9 = n * (2 * Real.pi * I) := by ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- Harmonics 1 to 8 turn: at the first step, none returns onto itself. -/
theorem harmonic_turns (a : ℕ) (h1 : 1 ≤ a) (h8 : a ≤ 8) :
    Complex.exp (2 * Real.pi * I * a / 9) ≠ 1 := by
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn' : ((a : ℂ) / 9) * (2 * Real.pi * I) = (n : ℂ) * (2 * Real.pi * I) := by
    rw [← hn]; ring
  have h : (a : ℂ) / 9 = n := mul_right_cancel₀ hpi hn'
  have h2 : (a : ℂ) = 9 * n := by rw [← h]; ring
  have h3 : ((a : ℤ) : ℂ) = ((9 * n : ℤ) : ℂ) := by push_cast; exact h2
  have h4 : (a : ℤ) = 9 * n := by exact_mod_cast h3
  omega

/-! ### 2. Their time: the axis after the three -/

/-- Their time axis is the fourth, of index 3, placed after the three space axes. -/
theorem time_after_the_three : (timeAxis : Fin 4).val = 3 := rfl

/-- Their `time` is the reading of that single coordinate. -/
theorem time_is_last_axis (x : Spacetime) : time x = x (Fin.last 3) := rfl

/-- Their band reads only time: the three space coordinates do not enter it. -/
theorem band_reads_only_time (Δ : ℝ) (p q : Spacetime) (h : time p = time q) :
    p ∈ band Δ ↔ q ∈ band Δ := by
  show (0 < time p ∧ time p < Δ) ↔ (0 < time q ∧ time q < Δ)
  rw [h]

/-! ### 3. Their spectral measure is a square: the phase is thrown away -/

variable {H : HilbertSpace} {L : FieldLabels}

/-- For every phase |c| = 1, the state c·v and the state v have the same spectral measure. -/
theorem phase_erased (T : WightmanTheory H L) (v : H.carrier) (c : ℂ) (hc : ‖c‖ = 1) :
    T.energyMomentum.diagonal (c • v) = T.energyMomentum.diagonal v := by
  ext B hB
  have h1 := T.energyMomentum.diagonalIdentity hB (c • v)
  have h2 := T.energyMomentum.diagonalIdentity hB v
  have hcc : conj c * c = 1 := by
    rw [Complex.conj_mul', hc]; norm_num
  have hC : ((T.energyMomentum.diagonal (c • v)).real B : ℂ) =
      ((T.energyMomentum.diagonal v).real B : ℂ) := by
    rw [h1, h2, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hcc, one_mul]
  have hR : (T.energyMomentum.diagonal (c • v)).real B =
      (T.energyMomentum.diagonal v).real B := by exact_mod_cast hC
  rw [measureReal_def, measureReal_def] at hR
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hR

/-! ### The union -/

structure TheClosureAndTheirSquare : Prop where
  ninth_still : ∀ n : ℤ, Complex.exp (2 * Real.pi * I * (9 * n) / 9) = 1
  eight_turn : ∀ a : ℕ, 1 ≤ a → a ≤ 8 → Complex.exp (2 * Real.pi * I * a / 9) ≠ 1
  time_after_the_three : (timeAxis : Fin 4).val = 3
  band_reads_only_time : ∀ (Δ : ℝ) (p q : Spacetime),
    time p = time q → (p ∈ band Δ ↔ q ∈ band Δ)

theorem the_closure_and_their_square : TheClosureAndTheirSquare where
  ninth_still := ninth_still
  eight_turn := harmonic_turns
  time_after_the_three := time_after_the_three
  band_reads_only_time := band_reads_only_time

-- French names kept as aliases (cited in the memoir and earlier documents).
alias neuvieme_immobile := ninth_still
alias harmonique_tourne := harmonic_turns
alias temps_apres_les_trois := time_after_the_three
alias temps_est_le_dernier_axe := time_is_last_axis
alias bande_ne_lit_que_le_temps := band_reads_only_time
alias phase_effacee := phase_erased
alias LaFermetureEtLeurCarre := TheClosureAndTheirSquare
alias la_fermeture_et_leur_carre := the_closure_and_their_square

end Bastos.ARC.Etape32

#print axioms Bastos.ARC.Etape32.ninth_still
#print axioms Bastos.ARC.Etape32.harmonic_turns
#print axioms Bastos.ARC.Etape32.band_reads_only_time
#print axioms Bastos.ARC.Etape32.phase_erased
#print axioms Bastos.ARC.Etape32.the_closure_and_their_square
