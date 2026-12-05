/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 17 of the plan: the trinitarian subtraction, and what they derived from the other one.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Source: The Trinitarian Subtraction (Bastos, May 2026): 1 − 1 does not give 0,
  it releases a third term, the interface. Bookkeeping subtraction (1 − 1 = 0) has
  no physical case.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Their gesture (bookkeeping subtraction). They divide the transfer by the value of the vacuum:
  outputNorm = λ₀⁻¹ · output (PasNorm, Sol v5). In energy, this is E − E_vac. The vacuum
  is subtracted from itself and falls to 0: they placed an address in the vacuum.
  (a) `vacuum_subtracted_from_itself`: the normalised transfer sends the vacuum to itself.

  What they derive from it. Once the vacuum is set at 0, the gap becomes « the distance from
  the first level to 0 », a band to be paid, then a limit to be controlled (the wall, the
  ascent: my steps outside the plan). All of this derives from the address placed at the centre.

  The trinitarian subtraction. On their odd block L, an address a and its mirror L − a
  are subtracted: (L − a) − a = L − 2a. The centre is empty, so this is never 0:
  it is odd, at least 1, the third term released.
  (b) `never_zero`: subtracting the mirror never gives 0.
  (c) `bottleneck`: at the bottleneck (a = L/2, the pair 4-5 when L = 9), it releases exactly 1.
  This 1 is what they call the gap: the forced relation, one turn, not a band.

  What Lean proves here: (a), (b), (c), each separately. That their spectral Δ is
  this 1 of the bottleneck is the author's reading (L); the piece that writes it in their
  objects is the next one, and it will be written as an equivalence.
  Sol corrects the proofs (lemma names, tactics), never the statements.
-/
import Etape16
import PasNorm

noncomputable section
namespace Bastos.ARC.Etape17
open YangMills MeasureTheory Bastos.ARC.V4 YM YM.Cells

/-- (a) Their bookkeeping subtraction: the vacuum, divided by its own value, returns
    to itself. In energy: E_vac − E_vac = 0. The address placed in the vacuum. -/
theorem vacuum_subtracted_from_itself {g : GaugeGroup} {C : YM.Family g.core}
    (V : ∀ N p, TransferVacuum C N p) (N p : ℕ) :
    outputNorm V N p (V N p).omega =ᵐ[mu C N p] ((V N p).omega : _ → ℂ) := by
  have hl : ((V N p).lambda0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (V N p).lambda0_pos.ne'
  filter_upwards [(V N p).eigen] with x hx
  simp only [outputNorm, hx, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]

/-- (b) The trinitarian subtraction on their block: address minus mirror is never 0. -/
theorem never_zero (L a : Nat) (hL : L % 2 = 1) (h2 : 2 * a ≤ L) :
    (L - a) - a = L - 2 * a ∧ (L - a) - a ≠ 0 ∧ ((L - a) - a) % 2 = 1 := by omega

/-- (c) At the bottleneck, it releases exactly 1. -/
theorem bottleneck (L : Nat) (hL : L % 2 = 1) : (L - L / 2) - L / 2 = 1 := by omega

/-- With L = 9: the pair 4-5, 5 − 4 = 1. -/
theorem bottleneck_nine : (9 - 4) - 4 = 1 := rfl

/-- (b) and (c) on their block, at every turn N. -/
theorem on_their_block (S : Schedule) (N : ℕ) :
    ((S.block N).val - (S.block N).val / 2) - (S.block N).val / 2 = 1 ∧
    ∀ a, 2 * a ≤ (S.block N).val → ((S.block N).val - a) - a ≠ 0 := by
  have hL : (S.block N).val % 2 = 1 := Nat.odd_iff.mp (Bastos.ARC.Etape3.odd_step S N).1
  exact ⟨bottleneck _ hL, fun a h2 => (never_zero _ a hL h2).2.1⟩

-- French names kept as aliases (cited in the memoir and earlier documents).
alias vide_soustrait_de_lui_meme := vacuum_subtracted_from_itself
alias jamais_zero := never_zero
alias goulot := bottleneck
alias goulot_neuf := bottleneck_nine
alias sur_leur_bloc := on_their_block

end Bastos.ARC.Etape17

#print axioms Bastos.ARC.Etape17.vacuum_subtracted_from_itself
#print axioms Bastos.ARC.Etape17.never_zero
#print axioms Bastos.ARC.Etape17.bottleneck
#print axioms Bastos.ARC.Etape17.on_their_block
