/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 31 of the ARC corpus of Filipe Bastos.
  The spectral measure of the normalised vacuum is the Dirac mass at 0.
  Repository OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.0.
-/
import Etape30

noncomputable section
namespace Bastos.ARC.Etape31

open YangMills MeasureTheory YangMills.ARC.Direct

variable {H : HilbertSpace} {L : FieldLabels}

/-- The whole spectral mass of the normalised vacuum lies at 0 of energy-momentum space. -/
theorem vacuum_measure_eq_dirac (T : WightmanTheory H L)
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
  rw [Bastos.ARC.Etape30.vacuum_does_not_move T h0 Ω hinv x, h0.spectralRepresentation, hinv,
    inner_self_eq_norm_sq_to_K, show ‖Ω‖ = 1 from h1.domain.normalizedVacuum]
  simp [charFun_dirac]

/-- The origin carries a mass exactly equal to one. -/
theorem vacuum_mass_at_seat (T : WightmanTheory H L)
    (h0 : T.W0) (h1 : T.W1) (h2 : T.W2) :
    (T.energyMomentum.diagonal T.fields.vacuum.1) ({0} : Set Spacetime) = 1 := by
  rw [vacuum_measure_eq_dirac T h0 h1 h2]
  simp

/-- Every open band above the seat has measure zero for the vacuum. -/
theorem vacuum_mass_in_band (T : WightmanTheory H L)
    (h0 : T.W0) (h1 : T.W1) (h2 : T.W2) (Δ : ℝ) :
    (T.energyMomentum.diagonal T.fields.vacuum.1) (band Δ) = 0 := by
  rw [vacuum_measure_eq_dirac T h0 h1 h2]
  have h : (0 : Spacetime) ∉ band Δ := Bastos.ARC.Etape30.seat_off_band Δ 0 rfl
  simp [Measure.dirac_apply' _ (band_open Δ).measurableSet, h]

-- French names kept as aliases (cited in the memoir and earlier documents).
alias mesure_vide_eq_dirac := vacuum_measure_eq_dirac
alias masse_vide_au_siege := vacuum_mass_at_seat
alias masse_vide_dans_bande := vacuum_mass_in_band

end Bastos.ARC.Etape31

#print axioms Bastos.ARC.Etape31.vacuum_measure_eq_dirac
#print axioms Bastos.ARC.Etape31.vacuum_mass_at_seat
#print axioms Bastos.ARC.Etape31.vacuum_mass_in_band
