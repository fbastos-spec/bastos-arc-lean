/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 31 du corpus ARC de Filipe Bastos.
  La mesure spectrale du vide normalisé est la masse de Dirac en 0.
  Dépôt OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.0.
-/
import Etape30

noncomputable section
namespace Bastos.ARC.Etape31

open YangMills MeasureTheory YangMills.ARC.Direct

variable {H : HilbertSpace} {L : FieldLabels}

/-- Toute la masse spectrale du vide normalisé se trouve en 0 de l’espace énergie-impulsion. -/
theorem mesure_vide_eq_dirac (T : WightmanTheory H L)
    (h0 : T.W0) (h1 : T.W1) (h2 : T.W2) :
    T.energyMomentum.diagonal T.fields.vacuum.1 = Measure.dirac (0 : Spacetime) := by
  let Ω := T.fields.vacuum.1
  letI : IsFiniteMeasure (T.energyMomentum.diagonal Ω) := T.energyMomentum.finite Ω
  have hinv (x : Spacetime) : T.translations.operator x Ω = Ω := by
    rw [← T.translationCompatibility x]
    exact h2.vacuumInvariant _
  change T.energyMomentum.diagonal Ω = _
  apply Measure.ext_of_charFun
  funext x
  rw [Bastos.ARC.Etape30.vide_ne_bouge_pas T h0 Ω hinv x, h0.spectralRepresentation, hinv,
    inner_self_eq_norm_sq_to_K, show ‖Ω‖ = 1 from h1.domain.normalizedVacuum]
  simp [charFun_dirac]

/-- L’origine porte une masse exactement égale à un. -/
theorem masse_vide_au_siege (T : WightmanTheory H L)
    (h0 : T.W0) (h1 : T.W1) (h2 : T.W2) :
    (T.energyMomentum.diagonal T.fields.vacuum.1) ({0} : Set Spacetime) = 1 := by
  rw [mesure_vide_eq_dirac T h0 h1 h2]
  simp

/-- Toute bande ouverte au-dessus du siège a mesure nulle pour le vide. -/
theorem masse_vide_dans_bande (T : WightmanTheory H L)
    (h0 : T.W0) (h1 : T.W1) (h2 : T.W2) (Δ : ℝ) :
    (T.energyMomentum.diagonal T.fields.vacuum.1) (bande Δ) = 0 := by
  rw [mesure_vide_eq_dirac T h0 h1 h2]
  have h : (0 : Spacetime) ∉ bande Δ := Bastos.ARC.Etape30.siege_hors_bande Δ 0 rfl
  simp [Measure.dirac_apply' _ (bande_ouverte Δ).measurableSet, h]

end Bastos.ARC.Etape31

#print axioms Bastos.ARC.Etape31.mesure_vide_eq_dirac
#print axioms Bastos.ARC.Etape31.masse_vide_au_siege
#print axioms Bastos.ARC.Etape31.masse_vide_dans_bande
