/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 10a of the plan: a continuous kernel on a compact set is uniformly approached by
  finite sums of products u(x) · v(y).
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Lean 4.32, Mathlib 81a5d257.

  Argument (complex Stone-Weierstrass, from Sol's inventory).
  1. On compact X × Y, the functions of the form Σ_j u_j(x) v_j(y), with u_j and v_j continuous,
     form a subalgebra of C(X × Y, ℂ), stable under conjugation and containing the constants.
  2. It separates points: two distinct points differ on X or on Y, and a continuous
     function of x alone (or of y alone) separates them (compact Hausdorff spaces: it suffices that
     continuous functions separate points, which holds on a compact metrisable space or, more
     generally, a completely regular one).
  3. By `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`, its closure
     is the whole space: every continuous kernel is a uniform limit of such sums.
-/
import Mathlib

noncomputable section
namespace Bastos.ARC.Etape10a

private theorem separates_points {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {z z' : Z} (hne : z ≠ z') : ∃ f : C(Z, ℂ), f z ≠ f z' := by
  obtain ⟨r, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := z)) (isClosed_singleton (x := z')) (Set.disjoint_singleton.mpr hne)
  refine ⟨⟨fun t => (r t : ℂ), Complex.continuous_ofReal.comp r.continuous⟩, ?_⟩
  change (r z : ℂ) ≠ (r z' : ℂ)
  rw [h0 (Set.mem_singleton z), h1 (Set.mem_singleton z')]
  norm_num

/-- Every continuous kernel on a product of compact sets is approached within ε, uniformly, by a
    finite sum of products u(x) · v(y). -/
theorem approx_by_products {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (k : C(X × Y, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (u : Fin m → C(X, ℂ)) (v : Fin m → C(Y, ℂ)),
      ∀ x y, ‖k (x, y) - ∑ j, u j x * v j y‖ ≤ ε := by
  classical
  let sums (f : C(X × Y, ℂ)) : Prop :=
    ∃ (m : ℕ) (u : Fin m → C(X, ℂ)) (v : Fin m → C(Y, ℂ)),
      ∀ x y, f (x, y) = ∑ j, u j x * v j y
  have single (f : C(X × Y, ℂ)) (u : C(X, ℂ)) (v : C(Y, ℂ))
      (h : ∀ x y, f (x, y) = u x * v y) : sums f := by
    refine ⟨1, fun _ => u, fun _ => v, ?_⟩
    simpa using h
  let A : StarSubalgebra ℂ C(X × Y, ℂ) :=
    { carrier := {f | sums f}
      algebraMap_mem' := fun c => single _ (ContinuousMap.const X c) 1 (by simp)
      add_mem' := by
        rintro f g ⟨m, u, v, hf⟩ ⟨n, a, b, hg⟩
        refine ⟨m+n, Fin.append u a, Fin.append v b, ?_⟩
        intro x y
        simp [Fin.sum_univ_add, hf x y, hg x y]
      mul_mem' := by
        rintro f g ⟨m, u, v, hf⟩ ⟨n, a, b, hg⟩
        let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
        refine ⟨m*n, fun j => u (e.symm j).1 * a (e.symm j).2,
          fun j => v (e.symm j).1 * b (e.symm j).2, ?_⟩
        intro x y
        rw [← e.sum_comp]
        simp only [Equiv.symm_apply_apply, ContinuousMap.mul_apply, Fintype.sum_prod_type,
          hf x y, hg x y, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      star_mem' := by
        rintro f ⟨m, u, v, hf⟩
        refine ⟨m, fun j => star (u j), fun j => star (v j), ?_⟩
        intro x y
        simp [hf x y, star_mul', star_sum] }
  have hsep : A.SeparatesPoints := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hne
    by_cases hx : x = x'
    · have hy : y ≠ y' := fun h => hne (Prod.ext hx h)
      obtain ⟨v, hv⟩ := separates_points hy
      let f : C(X × Y, ℂ) := ⟨fun p => v p.2, v.continuous.comp continuous_snd⟩
      exact ⟨_, ⟨f, single f 1 v (by simp [f]), rfl⟩, hv⟩
    · obtain ⟨u, hu⟩ := separates_points hx
      let f : C(X × Y, ℂ) := ⟨fun p => u p.1, u.continuous.comp continuous_fst⟩
      exact ⟨_, ⟨f, single f u 1 (by simp [f]), rfl⟩, hu⟩
  have hk : k ∈ closure (A : Set C(X × Y, ℂ)) := by
    change k ∈ A.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    trivial
  obtain ⟨f, hf, hdist⟩ := Metric.mem_closure_iff.mp hk ε hε
  obtain ⟨m, u, v, hsum⟩ : sums f := hf
  refine ⟨m, u, v, ?_⟩
  intro x y
  rw [← hsum x y]
  exact ((k - f).norm_coe_le_norm (x, y)).trans (by simpa only [dist_eq_norm] using hdist.le)

-- French names kept as aliases (cited in the memoir and earlier documents).
alias separe_points := separates_points
alias approche_par_produits := approx_by_products

end Bastos.ARC.Etape10a

#print axioms Bastos.ARC.Etape10a.approx_by_products
