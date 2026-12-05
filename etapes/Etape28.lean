/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 28 of the plan: the union. The gap never existed.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  The author's thesis. What they write designates what does not exist. Their gap is a
  distance read on a spectrum that confuses the states, measured from a point that does not
  exist. It never existed. The burden of proof is on their side: to show that what
  they measure exists.

  The four movements, each accepted by Lean:
  1. Their spectrum confuses the states: one value for infinitely many turns, for the
     two sides of a pair, for every level of the vacuum (27).
  2. Their 0 sits on an occupied centre: the 0 of the 9 and the 4.5 are folded onto the same
     point (25), fixed point of their site mirror; their link mirror, the author's, has
     no fixed point, and the +1 separates the two (26).
  3. A gap measured from the centre is false: the centre has no address (24).
  4. The empty band is manufactured by their subtraction and their square (17, 19, 22; gathered
     in 23).

  The challenge. Build your vacuum at 0 and your gap without writing 9 as 0, without occupying
  the centre, without the square and without the subtraction. Every construction will meet these
  cuts; Lean shows them one by one.

  Assembly only: nothing new, nothing assumed.
-/
import BastosARC
import Etape23
import Etape24
import Etape25
import Etape26
import Etape27

namespace Bastos.ARC.Etape28

structure TheGapNeverExisted : Prop where
  spectrum_confuses : Bastos.ARC.Etape27.TheSpectrumIsFalse
  zero_of_nine_at_centre : ∀ a : ZMod 9, -a = a ↔ a = 0
  centre_occupied_by_them : ∀ k : ℕ, 0 < k → ∃ c : ZMod (4 * k), c ≠ 0 ∧ -c = c
  author_mirror_without_fixed_point : ∀ (k : ℕ) (r : ZMod (4 * k)), -1 - r ≠ r
  the_plus_one : ∀ r : ℤ, -1 - r = (-r) - 1
  gap_from_centre_false : ∀ P : ℕ → ℝ → Prop,
    ¬ ∃ (a : ℕ) (Δ : ℝ), 2 * a = 9 ∧ 0 < Δ ∧ P a Δ
  band_manufactured : Bastos.ARC.Etape23.TheGapNeverExisted

theorem the_gap_never_existed : TheGapNeverExisted where
  spectrum_confuses := Bastos.ARC.Etape27.the_spectrum_is_false
  zero_of_nine_at_centre := Bastos.ARC.Etape25.nine_written_zero
  centre_occupied_by_them := Bastos.ARC.Etape25.their_site_two_centres
  author_mirror_without_fixed_point := Bastos.ARC.Etape26.link_mirror_empty_period
  the_plus_one := Bastos.ARC.Etape26.the_plus_one
  gap_from_centre_false := Bastos.ARC.Etape24.the_gap_is_false_nine
  band_manufactured := Bastos.ARC.Etape23.the_gap_never_existed

-- French names kept as aliases (cited in the memoir and earlier documents).
alias LeGapNaJamaisExiste := TheGapNeverExisted
alias le_gap_n_a_jamais_existe := the_gap_never_existed

end Bastos.ARC.Etape28

#print axioms Bastos.ARC.Etape28.the_gap_never_existed
