/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 9 du plan : un opérateur dont l'image tient dans un nombre fini de directions
  est compact.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Lean 4.32, Mathlib 81a5d257.

  À quoi sert cette étape : un noyau de la forme Σ_j u_j(x) v_j(y) envoie tout f sur
  Σ_j (∫ v_j f) · u_j, donc dans l'espace engendré par u_1, …, u_m. Cette étape dit qu'un
  tel opérateur est compact.

  Argument, avec les noms trouvés dans l'inventaire de Sol.
  1. L'espace S engendré par w_1, …, w_m est de dimension finie, donc complet et localement
     compact (`LocallyCompactSpace.of_finiteDimensional_of_complete`).
  2. A se factorise en A' : E → S (corestriction, continue), suivi de l'inclusion S → E.
  3. A' est compact, puisque son espace d'arrivée est localement compact
     (`isCompactOperator_of_locallyCompactSpace_dom`, qui demande en fait un espace d'arrivée
     localement compact, comme Sol l'a noté).
  4. Composer avec l'inclusion continue garde la compacité (`IsCompactOperator.clm_comp`).
-/
import Mathlib

noncomputable section
namespace Bastos.ARC.Etape9

/-- Un opérateur dont l'image tient dans l'espace engendré par m vecteurs est compact. -/
theorem rang_fini_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (m : ℕ) (w : Fin m → E)
    (hA : ∀ f, A f ∈ Submodule.span ℂ (Set.range w)) : IsCompactOperator A := by
  let S := Submodule.span ℂ (Set.range w)
  letI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  letI : LocallyCompactSpace S := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ S
  let B : E →L[ℂ] S := A.codRestrict S hA
  exact (isCompactOperator_of_locallyCompactSpace_dom B).clm_comp S.subtypeL

end Bastos.ARC.Etape9

#print axioms Bastos.ARC.Etape9.rang_fini_compact
