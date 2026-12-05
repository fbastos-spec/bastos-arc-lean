/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 1 of the plan. Two pieces, nothing else.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.
-/
import ChallengeSpec

namespace Bastos.ARC.Etape1
open YangMills

/-- Piece 1. Torsion is in their definition of the simple group
    (PublicTheory.lean, l. 39–45): order matters, 4-5 is not 5-4. -/
theorem torsion_in_simple {g : GaugeGroup} (hg : g.IsSimple) :
    ∃ X ∈ g.lieAlgebra, ∃ Y ∈ g.lieAlgebra, X * Y ≠ Y * X := by
  obtain ⟨⟨X, hX, Y, hY, h⟩, -⟩ := hg
  exact ⟨X, hX, Y, hY, fun e => h (by rw [e, sub_self])⟩

/-- Piece 2. The centre of a face is never a site: on an even side,
    2s ≠ 2x + 1 in ZMod l. This is the 4.5. -/
theorem face_centre_empty (l : ℕ) (hl : 2 ∣ l) (s x : ZMod l) :
    2 * s ≠ 2 * x + 1 := by
  intro h
  have h2 := congrArg (ZMod.castHom hl (ZMod 2)) h
  simp only [map_add, map_mul, map_one, map_ofNat] at h2
  have z : (2 : ZMod 2) = 0 := rfl
  rw [z, zero_mul, zero_mul, zero_add] at h2
  exact absurd h2 (by decide)

-- French names kept as aliases (cited in the memoir and earlier documents).
alias torsion_dans_simple := torsion_in_simple
alias centre_de_face_vide := face_centre_empty

end Bastos.ARC.Etape1

#print axioms Bastos.ARC.Etape1.torsion_in_simple
#print axioms Bastos.ARC.Etape1.face_centre_empty
