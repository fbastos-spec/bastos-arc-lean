/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
import WilsonBridge
import YM.Slice.Positive
noncomputable section
namespace Bastos.ARC.Transfert
open YangMills YM YM.Lattice YM.Slice YM.Wilson MeasureTheory
open scoped BigOperators
variable {G : YM.Gauge} {a : YM.Axis} {n : Side}

/-- Shifting the starting point of a cyclic configuration leaves the whole Wilson
    weight invariant, at every value of the coupling. -/
theorem cyclic_weight (β : ℝ) (u : Circle G a n) (b : Per n) :
    bare β (chain a (fun i => u (i+b))) = bare β (chain a u) := by
  rw [totalWeight, totalWeight]
  simp_rw [show ∀ i : Per n, i + 1 + b = i + b + 1 from fun i => add_right_comm i 1 b]
  exact
    (Equiv.prod_comp (Equiv.addRight b) (fun i => Slice.weight a β (u i).1 (u (i+1)).1 (u i).2))

theorem kernel_zero_coupling (x y : Leaf G a n) : heat a 0 x y = 1 := by
  simp [heat, Slice.weight, evenPart, threads]

/-- Integral action of the transfer kernel of the repository. -/
def transferOp (β : ℝ) (f : Leaf G a n → ℂ) (x : Leaf G a n) : ℂ :=
  ∫ y, heat a β x y * f y ∂(trans n G a)

theorem mean_at_zero_coupling (f : Leaf G a n → ℂ) (x : Leaf G a n) :
    transferOp 0 f x = ∫ y, f y ∂(trans n G a) := by
  simp [transferOp, kernel_zero_coupling]

theorem eigenvalues_at_zero_coupling {f : Leaf G a n → ℂ} {c : ℂ}
    (hn : f ≠ 0) (he : ∀ x, transferOp 0 f x = c * f x) :
    c = 0 ∨ c = 1 := by
  by_cases hz : c = 0
  · exact Or.inl hz
  right
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h; exact hn (funext h)
  have hconst (y) : f y = f x := by
    apply mul_left_cancel₀ hz
    rw [← he y, ← he x, mean_at_zero_coupling, mean_at_zero_coupling]
  have h := he x
  rw [mean_at_zero_coupling, show f = fun _ => f x from funext hconst] at h
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
  exact mul_right_cancel₀ hx (by simpa using h.symm : c * f x = 1 * f x)

#print axioms cyclic_weight
#print axioms kernel_zero_coupling
#print axioms mean_at_zero_coupling
#print axioms eigenvalues_at_zero_coupling
-- French names kept as aliases (cited in the memoir and earlier documents).
alias poids_cyclique := cyclic_weight
alias noyau_couplage_nul := kernel_zero_coupling
alias transfert := transferOp
alias moyenne_au_couplage_nul := mean_at_zero_coupling
alias valeurs_propres_au_couplage_nul := eigenvalues_at_zero_coupling

end Bastos.ARC.Transfert
