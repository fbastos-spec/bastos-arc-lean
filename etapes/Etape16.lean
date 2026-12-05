/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 16 of the plan, piece 8: the crossing, placed on their block.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  The ARC piece (compiled in the kernel: `revient_plus_haut`, `goulot_un_tour_plus_haut`).
  On the grid of 9: (9 − a)² = a² + 9 · (9 − 2a). The centre is empty (2a ≠ 9),
  so 9 − 2a is odd and at least 1: the address returns, at least one turn higher.

  The equivalence. Their passage from one turn to the next goes through a block L
  (`C.S.block N`), odd and at least 3 (step 3, `odd_step`). We write the same
  crossing with L instead of 9:
    (L − a)² = a² + L · (L − 2a),
  and, since L is odd, 2a ≠ L (their centre is empty), hence L − 2a ≥ 1:
    a² + L ≤ (L − a)².
  The mirror of an address returns at least one whole block higher. Nothing is
  added: it is the same address, one turn higher. With L = 9, this is the ARC piece.

  This file contains no added hypothesis. It is arithmetic.
  Sol corrects the proofs (lemma names, tactics), never the statements.
-/
import Etape3

namespace Bastos.ARC.Etape16
open YM YM.Cells

/-- The crossing, for every step L and every address a before the centre. -/
theorem crossing (L a : Nat) (h : 2 * a < L) :
    (L - a) * (L - a) = a * a + L * (L - 2 * a) := by
  obtain ⟨c, rfl⟩ : ∃ c, L = 2 * a + c := ⟨L - 2 * a, by omega⟩
  have e1 : 2 * a + c - a = a + c := by omega
  have e2 : 2 * a + c - 2 * a = c := by omega
  rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.add_mul,
    Nat.mul_comm c a]
  omega

/-- Odd step: the centre is empty, no address is its own mirror. -/
theorem empty_centre (L a : Nat) (hL : L % 2 = 1) : 2 * a ≠ L := by omega

/-- Odd step: the gap to the mirror is odd and at least 1. -/
theorem at_least_one_turn (L a : Nat) (hL : L % 2 = 1) (h2 : 2 * a ≤ L) :
    1 ≤ L - 2 * a ∧ (L - 2 * a) % 2 = 1 := by omega

/-- The address returns at least one whole step higher. -/
theorem returns_one_turn_higher (L a : Nat) (hL : L % 2 = 1) (h2 : 2 * a ≤ L) :
    a * a + L ≤ (L - a) * (L - a) := by
  have h : 2 * a < L := by omega
  rw [crossing L a h]
  have h1 : 1 ≤ L - 2 * a := by omega
  have := Nat.mul_le_mul_left L h1
  omega

/-- On their block, at every turn N: the crossing returns at least one block higher. -/
theorem on_their_block (S : Schedule) (N a : Nat)
    (h2 : 2 * a ≤ (S.block N).val) :
    a * a + (S.block N).val ≤ ((S.block N).val - a) * ((S.block N).val - a) := by
  have hodd := (Bastos.ARC.Etape3.odd_step S N).1
  have hL : (S.block N).val % 2 = 1 := Nat.odd_iff.mp hodd
  exact returns_one_turn_higher _ a hL h2

/-- With L = 9, this is the ARC piece: (9 − a)² = a² + 9 · (9 − 2a). -/
theorem nine (a : Nat) (h : 2 * a < 9) :
    (9 - a) * (9 - a) = a * a + 9 * (9 - 2 * a) := crossing 9 a h

-- French names kept as aliases (cited in the memoir and earlier documents).
alias croisement := crossing
alias centre_vide := empty_centre
alias au_moins_un_tour := at_least_one_turn
alias revient_un_tour_plus_haut := returns_one_turn_higher
alias sur_leur_bloc := on_their_block
alias neuf := nine

end Bastos.ARC.Etape16

#print axioms Bastos.ARC.Etape16.crossing
#print axioms Bastos.ARC.Etape16.returns_one_turn_higher
#print axioms Bastos.ARC.Etape16.on_their_block
