/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 29 of the plan: energy comes from torsion.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Addresses in the author's library:
  - La_torsion_au_centre_vide.lean (3 December): 4-5 is not 5-4; torsion closes
    or turns back, energy 0 or 4, nothing between; commutative, no torsion;
  - Yang_Mills_le_sablier v0.1, §2 and §7, and Yang_Mills_le_sablier_reels.lean: the centre
    of SU(3) is the 3-6-9, ω, ω², 1, with ω³ = 1;
  - step 1: the torsion XY ≠ YX is in their definition of the simple group.

  What Lean proves, in their objects:
  (a) `torsion_spring`: their Wilson energy is the torsion spring,
      1 − cos θ ≤ θ²/2 (E = ½ κ θ²).
  (b) `angle_from_seat`: their energy is 0 exactly at the seat, P = 1 (step 2).
      An angle « as small as one wishes » is measured from that seat: their occupied centre.
  (c) `centre_of_SU3`: on the centre of SU(3), 1, ω, ω² (ω³ = 1), their energy is 0,
      3/2, 3/2. Torsion around the centre is whole.
  (d) `nothing_between`: on the centre, no energy strictly between 0 and 3/2.
      There is no half-torsion: the centre is empty.

  Nothing is assumed. Sol corrects the proofs, never the statements.
-/
import Etape2
import Etape18

noncomputable section
namespace Bastos.ARC.Etape29
open Matrix

/-- (a) The torsion spring: 1 − cos θ ≤ θ²/2. -/
theorem torsion_spring (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := θ)
  linarith

/-- (b) The energy is zero exactly at the seat: the angle is measured from P = 1. -/
theorem angle_from_seat {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {P : Matrix m m ℂ} (hP : P ∈ unitaryGroup m ℂ) :
    Bastos.ARC.Etape18.energy P = 0 ↔ P = 1 := by
  have hc : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  unfold Bastos.ARC.Etape18.energy
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hc.ne']
  exact Bastos.ARC.Etape2.seat_iff hP

/-- ω, the third of a turn (library: Yang_Mills_le_sablier_reels). -/
def ω : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

theorem omega_cube : ω ^ 3 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω, pow_succ, Complex.mul_re, Complex.mul_im]
  · linear_combination (3 / 8 : ℝ) * h3
  · linear_combination (-(Real.sqrt 3) / 8) * h3

theorem omega_re : ω.re = -1/2 := rfl

theorem omega_sq_re : (ω ^ 2).re = -1/2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [pow_two, Complex.mul_re]
  simp only [ω]
  linear_combination (-1/4 : ℝ) * h3

/-- The energy of a central element c · 1 of size 3: 1 − Re c. -/
theorem central_energy (c : ℂ) :
    Bastos.ARC.Etape18.energy (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1 - c.re := by
  unfold Bastos.ARC.Etape18.energy
  rw [trace_smul, trace_one]
  simp [Complex.mul_re]

/-- (c) On the centre of SU(3): 0, 3/2, 3/2. -/
theorem centre_of_SU3 :
    Bastos.ARC.Etape18.energy ((1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 ∧
    Bastos.ARC.Etape18.energy (ω • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 3/2 ∧
    Bastos.ARC.Etape18.energy ((ω ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 3/2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [central_energy]; simp
  · rw [central_energy, omega_re]; norm_num
  · rw [central_energy, omega_sq_re]; norm_num

/-- (d) Nothing between: on the centre, no energy strictly between 0 and 3/2. -/
theorem nothing_between (c : ℂ) (hc : c = 1 ∨ c = ω ∨ c = ω ^ 2) :
    ¬ (0 < Bastos.ARC.Etape18.energy (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
       Bastos.ARC.Etape18.energy (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) < 3/2) := by
  obtain ⟨h1, h2, h3⟩ := centre_of_SU3
  rintro ⟨hpos, hlt⟩
  rcases hc with rfl | rfl | rfl
  · rw [h1] at hpos; exact lt_irrefl _ hpos
  · rw [h2] at hlt; exact lt_irrefl _ hlt
  · rw [h3] at hlt; exact lt_irrefl _ hlt

-- French names kept as aliases (cited in the memoir and earlier documents).
alias ressort_de_torsion := torsion_spring
alias angle_depuis_le_siege := angle_from_seat
alias energie_centrale := central_energy
alias centre_de_SU3 := centre_of_SU3
alias rien_entre := nothing_between

end Bastos.ARC.Etape29

#print axioms Bastos.ARC.Etape29.torsion_spring
#print axioms Bastos.ARC.Etape29.angle_from_seat
#print axioms Bastos.ARC.Etape29.omega_cube
#print axioms Bastos.ARC.Etape29.centre_of_SU3
#print axioms Bastos.ARC.Etape29.nothing_between
