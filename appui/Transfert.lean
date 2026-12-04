/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
import WilsonBridge
import YM.Slice.Positive
noncomputable section
namespace Bastos.ARC.Transfert
open YangMills YM YM.Lattice YM.Slice YM.Wilson MeasureTheory
open scoped BigOperators
variable {G : YM.Gauge} {a : YM.Axis} {n : Side}

/-- Décaler le point de départ d'une configuration cyclique laisse le poids
    de Wilson entier invariant, à toute valeur du couplage. -/
theorem poids_cyclique (β : ℝ) (u : Circle G a n) (b : Per n) :
    bare β (chain a (fun i => u (i+b))) = bare β (chain a u) := by
  rw [totalWeight, totalWeight]
  simp_rw [show ∀ i : Per n, i + 1 + b = i + b + 1 from fun i => add_right_comm i 1 b]
  exact
    (Equiv.prod_comp (Equiv.addRight b) (fun i => Slice.weight a β (u i).1 (u (i+1)).1 (u i).2))

theorem noyau_couplage_nul (x y : Leaf G a n) : heat a 0 x y = 1 := by
  simp [heat, Slice.weight, evenPart, threads]

/-- Action intégrale du noyau de transfert du dépôt. -/
def transfert (β : ℝ) (f : Leaf G a n → ℂ) (x : Leaf G a n) : ℂ :=
  ∫ y, heat a β x y * f y ∂(trans n G a)

theorem moyenne_au_couplage_nul (f : Leaf G a n → ℂ) (x : Leaf G a n) :
    transfert 0 f x = ∫ y, f y ∂(trans n G a) := by
  simp [transfert, noyau_couplage_nul]

theorem valeurs_propres_au_couplage_nul {f : Leaf G a n → ℂ} {c : ℂ}
    (hn : f ≠ 0) (he : ∀ x, transfert 0 f x = c * f x) :
    c = 0 ∨ c = 1 := by
  by_cases hz : c = 0
  · exact Or.inl hz
  right
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h; exact hn (funext h)
  have hconst (y) : f y = f x := by
    apply mul_left_cancel₀ hz
    rw [← he y, ← he x, moyenne_au_couplage_nul, moyenne_au_couplage_nul]
  have h := he x
  rw [moyenne_au_couplage_nul, show f = fun _ => f x from funext hconst] at h
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
  exact mul_right_cancel₀ hx (by simpa using h.symm : c * f x = 1 * f x)

#print axioms poids_cyclique
#print axioms noyau_couplage_nul
#print axioms moyenne_au_couplage_nul
#print axioms valeurs_propres_au_couplage_nul
end Bastos.ARC.Transfert
