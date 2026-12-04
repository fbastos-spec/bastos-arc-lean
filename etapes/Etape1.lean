/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 1 du plan. Deux pièces, rien d'autre.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.
-/
import ChallengeSpec

namespace Bastos.ARC.Etape1
open YangMills

/-- Pièce 1. La torsion est dans leur définition du groupe simple
    (PublicTheory.lean, l. 39–45) : l'ordre compte, 4-5 n'est pas 5-4. -/
theorem torsion_dans_simple {g : GaugeGroup} (hg : g.IsSimple) :
    ∃ X ∈ g.lieAlgebra, ∃ Y ∈ g.lieAlgebra, X * Y ≠ Y * X := by
  obtain ⟨⟨X, hX, Y, hY, h⟩, -⟩ := hg
  exact ⟨X, hX, Y, hY, fun e => h (by rw [e, sub_self])⟩

/-- Pièce 2. Le centre d'une face n'est jamais un site : sur un côté pair,
    2s ≠ 2x + 1 dans ZMod l. C'est le 4,5. -/
theorem centre_de_face_vide (l : ℕ) (hl : 2 ∣ l) (s x : ZMod l) :
    2 * s ≠ 2 * x + 1 := by
  intro h
  have h2 := congrArg (ZMod.castHom hl (ZMod 2)) h
  simp only [map_add, map_mul, map_one, map_ofNat] at h2
  have z : (2 : ZMod 2) = 0 := rfl
  rw [z, zero_mul, zero_mul, zero_add] at h2
  exact absurd h2 (by decide)

end Bastos.ARC.Etape1

#print axioms Bastos.ARC.Etape1.torsion_dans_simple
#print axioms Bastos.ARC.Etape1.centre_de_face_vide
