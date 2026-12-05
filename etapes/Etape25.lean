/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 25 of the plan: the 0 of the 9 and the 4.5 are the same, at two levels.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Piece of the corpus: the Founding Figure. The circle is the 9, the closure; its centre
  is 4.5, half of 9; the eight positions are on the circle. The mirror is
  a ↦ 9 − a; its fixed point is the centre.

  The link Sol asked for, written in their objects: their 0 is the fixed point of their
  mirror. When 9 is written as 0, the mirror a ↦ 9 − a becomes a ↦ −a, and its fixed
  point moves from the centre (4.5, without address) to 0 (an address). The 0 of the 9 and the 4.5 are
  the same point: the centre, folded onto the closure.
  (a) `mirror_without_fixed_point`: on the grid, a + a = 9 has no integer solution;
      the centre of the mirror has no address.
  (b) `nine_written_zero`: with 9 written as 0 (Fin 9 = ZMod 9), −a = a exactly at a = 0;
      the centre of the mirror has become the 0.
  (c) `their_site_two_centres`: on their site ZMod l, with l a multiple of 4 (step 3),
      −c = c has two solutions, 0 and the opposite point, c ≠ 0: the centre has an address, and the
      0 is another. Their lattice houses the centre twice.
  (d) their vacuum is set at 0 (step 17), that is, at the fixed point of their mirror.
  Their gap is therefore measured from the folded centre; on the grid, that centre has no
  address (step 24).

  Nothing is assumed. Sol corrects the proofs, never the statements.
-/
import Etape24

noncomputable section
namespace Bastos.ARC.Etape25
open YM YM.Cells

/-- (a) The centre of the mirror of the grid has no address. -/
theorem mirror_without_fixed_point : ¬ ∃ a : ℕ, a + a = 9 := by
  rintro ⟨a, h⟩; omega

/-- (b) 9 written as 0: the fixed point of the mirror becomes the 0. -/
theorem nine_written_zero : ∀ a : ZMod 9, -a = a ↔ a = 0 := by decide

/-- (c) On their site of period 4k: the mirror has a nonzero fixed point, the centre. -/
theorem their_site_two_centres (k : ℕ) (hk : 0 < k) :
    ∃ c : ZMod (4 * k), c ≠ 0 ∧ -c = c := by
  haveI : NeZero (4 * k) := ⟨by omega⟩
  refine ⟨((2 * k : ℕ) : ZMod (4 * k)), ?_, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  · rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add,
      show 2 * k + 2 * k = 4 * k by omega, ZMod.natCast_self]

/-- (c) on their schedule: the period is 4k (step 3, even_space). -/
theorem on_their_period (S : Schedule) (p : ℕ) :
    ∃ k, 0 < k ∧ (S.period p).val = 4 * k ∧
      ∃ c : ZMod (4 * k), c ≠ 0 ∧ -c = c := by
  obtain ⟨k, hk⟩ := Bastos.ARC.Etape3.even_space S p
  have hpos := (S.period p).pos
  refine ⟨k, by omega, hk, their_site_two_centres k (by omega)⟩

-- French names kept as aliases (cited in the memoir and earlier documents).
alias miroir_sans_point_fixe := mirror_without_fixed_point
alias neuf_ecrit_zero := nine_written_zero
alias leur_site_deux_centres := their_site_two_centres
alias sur_leur_periode := on_their_period

end Bastos.ARC.Etape25

#print axioms Bastos.ARC.Etape25.mirror_without_fixed_point
#print axioms Bastos.ARC.Etape25.nine_written_zero
#print axioms Bastos.ARC.Etape25.their_site_two_centres
#print axioms Bastos.ARC.Etape25.on_their_period
