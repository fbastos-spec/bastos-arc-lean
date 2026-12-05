/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 18 of the plan: their energy erases the pair and the turn.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Pieces of the corpus (addresses):
  - Les Nombres Premiers n'ont jamais été cachés v2, Theorem 6 (a), conjugate collapse:
    under the square, a and 9 − a land on the same address;
  - Le Carré Notifié v0.3, Theorem 2.1 (the fibres of the square are the pairs) and
    Theorem 2.2 (the minimal receipt: one bit, which side of the pair one came from).

  The equivalence in their objects.
  Their plaquette energy is 1 − Re tr(P) / size (step 2). Going round the plaquette
  the other way means taking star P, which is the inverse of P (P unitary).
  (a) `pair_erased`: Re tr(star P) = Re tr(P). The energy does not distinguish 4-5 from 5-4.
  (b) `torsion_bit`: Im tr(star P) = − Im tr(P). The direction of travel lives in the imaginary
      part; their energy does not read it. This is the bit of the receipt, thrown away.
  (c) `turn_erased`: for a single phase, cos(θ + 2πt) = cos θ for every integer t.
      The number of turns is not read.
  (d) `mirror_erased`: cos(−θ) = cos θ. The pair θ, −θ lands on the same value.

  Nothing is assumed. Sol corrects the proofs, never the statements.
-/
import Etape2

namespace Bastos.ARC.Etape18
open Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Their plaquette energy. -/
noncomputable def energy (P : Matrix m m ℂ) : ℝ :=
  1 - (trace P).re / Fintype.card m

/-- The reverse path is still in their group, and it is indeed the inverse. -/
theorem reverse_path {P : Matrix m m ℂ} (hP : P ∈ unitaryGroup m ℂ) :
    star P ∈ unitaryGroup m ℂ ∧ star P * P = 1 :=
  ⟨Unitary.star_mem hP, (mem_unitaryGroup_iff').mp hP⟩

/-- (a) The erased pair: same real part of the trace in both directions. -/
theorem pair_erased (P : Matrix m m ℂ) : (trace (star P)).re = (trace P).re := by
  rw [star_eq_conjTranspose, trace_conjTranspose]
  exact Complex.conj_re _

/-- (b) The torsion bit: the imaginary part changes sign with the direction. -/
theorem torsion_bit (P : Matrix m m ℂ) : (trace (star P)).im = -(trace P).im := by
  rw [star_eq_conjTranspose, trace_conjTranspose]
  exact Complex.conj_im _

/-- (a) in energy: 4-5 and 5-4 have the same plaquette energy. -/
theorem pair_energy (P : Matrix m m ℂ) : energy (star P) = energy P := by
  simp only [energy, pair_erased]

/-- (c) The erased turn. -/
theorem turn_erased (θ : ℝ) (t : ℤ) : Real.cos (θ + t * (2 * Real.pi)) = Real.cos θ :=
  Real.cos_add_int_mul_two_pi θ t

/-- (d) The erased mirror. -/
theorem mirror_erased (θ : ℝ) : Real.cos (-θ) = Real.cos θ := Real.cos_neg θ

-- French names kept as aliases (cited in the memoir and earlier documents).
alias energie := energy
alias parcours_inverse := reverse_path
alias paire_effacee := pair_erased
alias bit_de_torsion := torsion_bit
alias energie_paire := pair_energy
alias tour_efface := turn_erased
alias miroir_efface := mirror_erased

end Bastos.ARC.Etape18

#print axioms Bastos.ARC.Etape18.reverse_path
#print axioms Bastos.ARC.Etape18.pair_erased
#print axioms Bastos.ARC.Etape18.torsion_bit
#print axioms Bastos.ARC.Etape18.pair_energy
#print axioms Bastos.ARC.Etape18.turn_erased
#print axioms Bastos.ARC.Etape18.mirror_erased
