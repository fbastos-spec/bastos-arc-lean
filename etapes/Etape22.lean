/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 22 of the plan: Wilson taken apart. We do not replace Wilson: we open it to see
  what it threw away. Reverse engineering (ARC).
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Pieces of the corpus: Le Carré Notifié v0.3 (the square seals, the receipt is one bit);
  Nombres Premiers v2, Th 6 (a) (conjugate collapse); n = 9 × turns + address.

  What we find in their plaquette energy, for a phase θ:
  (a) `wilson_is_a_square`: 1 − cos θ = 2 · sin²(θ/2). Wilson is a square: the square of the
      half-angle. The half is there, at the centre.
  (b) `half_angle_flips`: sin((θ + 2π)/2) = − sin(θ/2). Before the square, the half-angle
      carries the turn: one more turn flips its sign. This is the bit.
  (c) `square_drops_the_bit`: after the square, θ and θ + 2π give the same energy. The bit of the
      turn is thrown away by the square, exactly the conjugate collapse.
  (d) `wilson_below_every_turn`: for every integer turn n, 1 − cos θ ≤ (θ + 2πn)²/2.
      Wilson is the lower envelope of all turns (Villain keeps them one by one): it
      keeps the lowest value and forgets which turn it came from.

  The hole of Wilson, then: the sign of the half-angle (the bit of the turn) and the count of turns.
  Nothing is assumed. Sol corrects the proofs, never the statements.
-/
import Mathlib

namespace Bastos.ARC.Etape22

/-- (a) Wilson is the square of the half-angle. -/
theorem wilson_is_a_square (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul_eq_one_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith

/-- (b) Before the square, a turn flips the half-angle: the bit is there. -/
theorem half_angle_flips (θ : ℝ) :
    Real.sin ((θ + 2 * Real.pi) / 2) = - Real.sin (θ / 2) := by
  rw [show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring, Real.sin_add_pi]

/-- (c) After the square, the bit is thrown away: same energy one turn further. -/
theorem square_drops_the_bit (θ : ℝ) :
    2 * Real.sin ((θ + 2 * Real.pi) / 2) ^ 2 = 2 * Real.sin (θ / 2) ^ 2 := by
  rw [half_angle_flips, neg_sq]

/-- (c) The bit exists: the half-angle distinguishes θ from θ + 2π as soon as sin(θ/2) ≠ 0. -/
theorem the_bit_exists (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    Real.sin ((θ + 2 * Real.pi) / 2) ≠ Real.sin (θ / 2) := by
  rw [half_angle_flips]
  intro e
  exact h (by linarith)

/-- (d) Wilson passes below every turn: it keeps the lowest and forgets the turn. -/
theorem wilson_below_every_turn (θ : ℝ) (n : ℤ) :
    1 - Real.cos θ ≤ (θ + n * (2 * Real.pi)) ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := θ + n * (2 * Real.pi))
  rw [Real.cos_add_int_mul_two_pi] at h
  linarith

-- French names kept as aliases (cited in the memoir and earlier documents).
alias wilson_est_un_carre := wilson_is_a_square
alias demi_tour_retourne := half_angle_flips
alias carre_jette_le_bit := square_drops_the_bit
alias le_bit_existe := the_bit_exists
alias wilson_sous_chaque_tour := wilson_below_every_turn

end Bastos.ARC.Etape22

#print axioms Bastos.ARC.Etape22.wilson_is_a_square
#print axioms Bastos.ARC.Etape22.half_angle_flips
#print axioms Bastos.ARC.Etape22.square_drops_the_bit
#print axioms Bastos.ARC.Etape22.the_bit_exists
#print axioms Bastos.ARC.Etape22.wilson_below_every_turn
