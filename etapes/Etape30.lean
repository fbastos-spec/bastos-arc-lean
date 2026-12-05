/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 30 of the plan: their gap is read from the seat (piece 11.18).
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Source in the corpus: Le revirement, §3; layer 3; Le gap n'a jamais existé, 11.18.

  Their target, word for word (appui/ARC_Direct.lean):
    band Δ = {p | 0 < time p ∧ time p < Δ}
    Gap T  = ∃ Δ > 0, T.energyMomentum.projection (band Δ) = 0

  What Lean shows here, on their own definitions, with no added hypothesis:
  1. The lower edge of their band is 0, and this 0 is exactly the fixed point of the site
     mirror E ↦ -E. Their Gap T is rewritten word for word with « the fixed point of the site
     mirror » in place of 0 (`gap_read_from_seat`).
  2. The point 0 is removed by the definition, not by a measurement: no state of energy
     0 is in the band (`seat_off_band`).
  3. The link mirror E ↦ -1 - E puts its fixed point at -1/2: between two integer
     addresses, on none (`link_mirror_between_addresses`, `half_without_address`).
     This is the empty centre; the +1 of step 26 separates the two seats.
  4. The vacuum, fixed by all their translations, does not see the translation: its
     characteristic function is the same at every point as at 0 (`vacuum_does_not_move`).
     Their vacuum is seated by construction (step 17: ΘΩ = Ω).
  5. Counterweight, written so that nobody forgets it: the gap itself does not depend
     on the origin (`gap_without_origin`). What depends on the choice is the seat
     from which the gap is read, not its value.
-/
import ARC_Direct

noncomputable section
namespace Bastos.ARC.Etape30
open YangMills YangMills.ARC.Direct

/-- The fixed point of the site mirror on energies: only 0. -/
theorem site_mirror_seat (E : ℝ) : -E = E ↔ E = 0 := by
  constructor
  · intro h; linarith
  · intro h; rw [h, neg_zero]

/-- The fixed point of the link mirror: -1/2, between two addresses. -/
theorem link_mirror_between_addresses (E : ℝ) : -1 - E = E ↔ E = -1 / 2 := by
  constructor
  · intro h; linarith
  · intro h; rw [h]; norm_num

/-- No integer address is this fixed point. -/
theorem half_without_address (n : ℤ) : (n : ℝ) ≠ -1 / 2 := by
  intro h
  have h2 : ((2 * n : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : (2 * n : ℤ) = -1 := by exact_mod_cast h2
  omega

/-- Their band, rewritten: the lower edge is the fixed point of the site mirror. -/
theorem band_from_seat (Δ : ℝ) :
    {p : Spacetime | ∃ s : ℝ, -s = s ∧ s < time p ∧ time p < Δ} = band Δ := by
  ext p
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    have : s = 0 := (site_mirror_seat s).mp hs
    subst this
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨0, neg_zero, h1, h2⟩

/-- The seat is removed by the definition: no point of energy 0 in the band. -/
theorem seat_off_band (Δ : ℝ) (p : Spacetime) (hp : time p = 0) : p ∉ band Δ := by
  intro h
  have h1 : 0 < time p := h.1
  rw [hp] at h1
  exact lt_irrefl 0 h1

variable {H : HilbertSpace} {L : FieldLabels}

/-- Their Gap T, word for word, read from the fixed point of the site mirror. -/
theorem gap_read_from_seat (T : WightmanTheory H L) :
    Gap T ↔ ∃ Δ : ℝ, 0 < Δ ∧ T.energyMomentum.projection
      {p : Spacetime | ∃ s : ℝ, -s = s ∧ s < time p ∧ time p < Δ} = 0 := by
  constructor
  · rintro ⟨Δ, hΔ, hP⟩
    exact ⟨Δ, hΔ, by rw [band_from_seat]; exact hP⟩
  · rintro ⟨Δ, hΔ, hP⟩
    rw [band_from_seat] at hP
    exact ⟨Δ, hΔ, hP⟩

/-- The vacuum fixed by all translations does not see the translation:
    its characteristic function takes everywhere the value it takes at 0. -/
theorem vacuum_does_not_move (T : WightmanTheory H L) (h0 : T.W0) (v : H.carrier)
    (hv : ∀ x, T.translations.operator x v = v) (x : Spacetime) :
    MeasureTheory.charFun (T.energyMomentum.diagonal v) x =
      MeasureTheory.charFun (T.energyMomentum.diagonal v) 0 := by
  rw [h0.spectralRepresentation v x, h0.spectralRepresentation v 0, hv x, hv 0]

/-- Counterweight: the gap between two levels does not depend on the origin. -/
theorem gap_without_origin (b E₀ E₁ : ℝ) : (E₁ - b) - (E₀ - b) = E₁ - E₀ := by ring

/-- The union of piece 11.18. -/
structure TheGapIsReadFromTheSeat : Prop where
  site_seat : ∀ E : ℝ, -E = E ↔ E = 0
  link_seat : ∀ E : ℝ, -1 - E = E ↔ E = -1 / 2
  centre_without_address : ∀ n : ℤ, (n : ℝ) ≠ -1 / 2
  band_from_seat : ∀ Δ : ℝ,
    {p : Spacetime | ∃ s : ℝ, -s = s ∧ s < time p ∧ time p < Δ} = band Δ
  seat_removed : ∀ (Δ : ℝ) (p : Spacetime), time p = 0 → p ∉ band Δ
  spread : ∀ b E₀ E₁ : ℝ, (E₁ - b) - (E₀ - b) = E₁ - E₀

theorem the_gap_is_read_from_the_seat : TheGapIsReadFromTheSeat where
  site_seat := site_mirror_seat
  link_seat := link_mirror_between_addresses
  centre_without_address := half_without_address
  band_from_seat := band_from_seat
  seat_removed := seat_off_band
  spread := gap_without_origin

-- French names kept as aliases (cited in the memoir and earlier documents).
alias siege_du_miroir_site := site_mirror_seat
alias miroir_lien_entre_deux_adresses := link_mirror_between_addresses
alias demi_sans_adresse := half_without_address
alias bande_depuis_le_siege := band_from_seat
alias siege_hors_bande := seat_off_band
alias gap_lu_depuis_le_siege := gap_read_from_seat
alias vide_ne_bouge_pas := vacuum_does_not_move
alias ecart_sans_origine := gap_without_origin
alias LeGapEstLuDepuisLeSiege := TheGapIsReadFromTheSeat
alias le_gap_est_lu_depuis_le_siege := the_gap_is_read_from_the_seat

end Bastos.ARC.Etape30

#print axioms Bastos.ARC.Etape30.gap_read_from_seat
#print axioms Bastos.ARC.Etape30.vacuum_does_not_move
#print axioms Bastos.ARC.Etape30.half_without_address
#print axioms Bastos.ARC.Etape30.the_gap_is_read_from_the_seat
