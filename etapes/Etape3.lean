/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 3 of the plan: the mirror without a seat, the odd turns, the even space.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.
  Each piece takes one of their theorems or one field of their structure, under its ARC name.
-/
import YM.Cells.Cut
import YM.Lattice.Scale

namespace Bastos.ARC.Etape3
open YM YM.Cells YM.Lattice

/-- Piece 4. Their mirror `link` (Cut.lean, l. 86): no site stays on its own side
    after reflection. The centre of the mirror is nobody's place. -/
theorem mirror_without_seat {n : Side} (C : Cut n) (h : C.kind = .link) {x}
    (hx : x ∈ C.sector) : C.reflect x ∉ C.sector :=
  C.link_switch h hx

/-- Piece 5. Their scale step (Scale.lean, l. 30–31): every block is odd,
    and at least 3. -/
theorem odd_step (S : Schedule) (m : ℕ) :
    Odd (S.block m).val ∧ 3 ≤ (S.block m).val :=
  ⟨S.block_odd m, S.block_large m⟩

/-- Piece 5 bis. The denominator, product of the blocks, stays odd at every turn
    (Scale.lean, l. 55). -/
theorem odd_turns (S : Schedule) (m : ℕ) : Odd (S.denominator m).val :=
  S.den_odd m

/-- Piece 6. Their space (Scale.lean, l. 33): the period is a multiple of 4, hence even.
    Space is written with seats, scale without. -/
theorem even_space (S : Schedule) (p : ℕ) : 4 ∣ (S.period p).val :=
  S.period_four p

-- French names kept as aliases (cited in the memoir and earlier documents).
alias miroir_sans_siege := mirror_without_seat
alias pas_impair := odd_step
alias tours_impairs := odd_turns
alias espace_pair := even_space

end Bastos.ARC.Etape3

#print axioms Bastos.ARC.Etape3.mirror_without_seat
#print axioms Bastos.ARC.Etape3.odd_step
#print axioms Bastos.ARC.Etape3.odd_turns
#print axioms Bastos.ARC.Etape3.even_space
