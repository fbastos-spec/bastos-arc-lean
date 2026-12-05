/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 9 of the plan: an operator whose image fits in finitely many directions
  is compact.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Lean 4.32, Mathlib 81a5d257.

  What this step is for: a kernel of the form Σ_j u_j(x) v_j(y) sends every f to
  Σ_j (∫ v_j f) · u_j, hence into the span of u_1, …, u_m. This step says that such
  an operator is compact.

  Argument, with the names found in Sol's inventory.
  1. The span S of w_1, …, w_m is finite-dimensional, hence complete and locally
     compact (`LocallyCompactSpace.of_finiteDimensional_of_complete`).
  2. A factors as A' : E → S (corestriction, continuous), followed by the inclusion S → E.
  3. A' is compact, since its codomain is locally compact
     (`isCompactOperator_of_locallyCompactSpace_dom`, which actually asks for a locally
     compact codomain, as Sol noted).
  4. Composing with the continuous inclusion keeps compactness (`IsCompactOperator.clm_comp`).
-/
import Mathlib

noncomputable section
namespace Bastos.ARC.Etape9

/-- An operator whose image fits in the span of m vectors is compact. -/
theorem finite_rank_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (m : ℕ) (w : Fin m → E)
    (hA : ∀ f, A f ∈ Submodule.span ℂ (Set.range w)) : IsCompactOperator A := by
  let S := Submodule.span ℂ (Set.range w)
  letI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  letI : LocallyCompactSpace S := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ S
  let B : E →L[ℂ] S := A.codRestrict S hA
  exact (isCompactOperator_of_locallyCompactSpace_dom B).clm_comp S.subtypeL

-- French names kept as aliases (cited in the memoir and earlier documents).
alias rang_fini_compact := finite_rank_compact

end Bastos.ARC.Etape9

#print axioms Bastos.ARC.Etape9.finite_rank_compact
