/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 19 du plan : leur normalisation est la soustraction comptable du vide,
  et elle fabrique le trou.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Pièce du corpus (adresse) : ARC_Jauge_Artefacts_2026-12-02.lean,
  `projection_fabrique_trou_spectral` et `projection_efface_niveau_vide`, reprises ici
  mot pour mot sous le nom `H_eff`.

  L'équivalence dans leurs objets.
  (a) `niveau_lu` : sur un état propre de valeur μ, leur transfert normalisé lit μ / λ₀.
      En énergie (logarithme du transfert) : log λ₀ − log μ = E − E_vide.
      C'est H_eff, la soustraction comptable du vide (étape 17 : le vide tombe à 0).
  (b) `niveau_efface` : multiplier le transfert par c > 0 déplace le niveau du vide
      (log(c λ₀) ≠ log λ₀ quand c ≠ 1) mais laisse la lecture inchangée. Deux vides de
      niveaux différents donnent la même image : la normalisation efface d'où elle part.
  (c) `projection_fabrique_trou_spectral` (bibliothèque) : si le vide réel a un niveau
      E_vide et une paroi Δ, la soustraction H_eff pose le vide à 0 et fait apparaître
      une bande vide (0, Δ). Le trou est produit par la soustraction.

  Rien n'est mis en hypothèse au-delà des énoncés de la bibliothèque.
  Sol corrige les preuves, jamais les énoncés.
-/
import Etape17

noncomputable section
namespace Bastos.ARC.Etape19
open YangMills YM.Slice MeasureTheory Bastos.ARC.V4

/-- (a) Leur lecture d'un état propre : μ / λ₀. -/
theorem niveau_lu {g : GaugeGroup} {C : YM.Family g.core}
    (V : ∀ N p, VideTransfert C N p) (N p : ℕ) (f : Etat C N p) (μ : ℝ)
    (hf : (sortie C N p f : _ → ℂ) =ᵐ[mu C N p] fun x => (μ : ℂ) * f x) :
    sortieNorm V N p f =ᵐ[mu C N p] fun x => ((μ / (V N p).lambda0 : ℝ) : ℂ) * f x := by
  filter_upwards [hf] with x hx
  simp only [sortieNorm, hx, Complex.ofReal_div]
  ring

/-- (a) en énergie : la lecture est la soustraction E − E_vide. -/
theorem lecture_est_soustraction (l μ : ℝ) (hl : 0 < l) (hμ : 0 < μ) :
    -Real.log (μ / l) = Real.log l - Real.log μ := by
  rw [Real.log_div hμ.ne' hl.ne']; ring

/-- (b) Le niveau du vide est effacé : changer d'échelle ne change pas la lecture. -/
theorem niveau_efface (c l μ : ℝ) (hc : 0 < c) (hl : 0 < l) (hμ : 0 < μ) :
    Real.log (c * l) - Real.log (c * μ) = Real.log l - Real.log μ := by
  rw [Real.log_mul hc.ne' hl.ne', Real.log_mul hc.ne' hμ.ne']; ring

/-- La soustraction comptable du vide (bibliothèque, 2 décembre 2026). -/
def H_eff (E_vide E : ℝ) : ℝ := E - E_vide

/-- (c) Bibliothèque : la soustraction fabrique le trou spectral. -/
theorem projection_fabrique_trou_spectral (E_vide Δ : ℝ) (hΔ : 0 < Δ)
    (S : Set ℝ) (hvide : E_vide ∈ S) (hparoi : ∀ E ∈ S, E = E_vide ∨ E_vide + Δ ≤ E) :
    H_eff E_vide E_vide = 0 ∧
    (∀ E ∈ S, H_eff E_vide E = 0 ∨ Δ ≤ H_eff E_vide E) ∧
    (∀ E ∈ S, ¬ (0 < H_eff E_vide E ∧ H_eff E_vide E < Δ)) := by
  refine ⟨by unfold H_eff; ring, ?_, ?_⟩
  · intro E hE
    rcases hparoi E hE with rfl | hle
    · left; unfold H_eff; ring
    · right; unfold H_eff; linarith
  · intro E hE ⟨hpos, hlt⟩
    rcases hparoi E hE with rfl | hle
    · unfold H_eff at hpos; linarith
    · unfold H_eff at hlt; linarith

/-- (b) Bibliothèque : deux vides de niveaux différents, même image. -/
theorem projection_efface_niveau_vide (E1 E2 Δ : ℝ) :
    (∀ y : ℝ, (∃ E : ℝ, (E = E1 ∨ E1 + Δ ≤ E) ∧ H_eff E1 E = y) ↔
              (∃ E : ℝ, (E = E2 ∨ E2 + Δ ≤ E) ∧ H_eff E2 E = y)) ∧
    H_eff E1 E1 = H_eff E2 E2 := by
  constructor
  · intro y
    constructor
    · rintro ⟨E, hE, hy⟩
      refine ⟨E - E1 + E2, ?_, ?_⟩
      · rcases hE with rfl | hle
        · left; ring
        · right; linarith
      · unfold H_eff at hy ⊢; linarith
    · rintro ⟨E, hE, hy⟩
      refine ⟨E - E2 + E1, ?_, ?_⟩
      · rcases hE with rfl | hle
        · left; ring
        · right; linarith
      · unfold H_eff at hy ⊢; linarith
  · unfold H_eff; ring

end Bastos.ARC.Etape19

#print axioms Bastos.ARC.Etape19.niveau_lu
#print axioms Bastos.ARC.Etape19.lecture_est_soustraction
#print axioms Bastos.ARC.Etape19.niveau_efface
#print axioms Bastos.ARC.Etape19.projection_fabrique_trou_spectral
#print axioms Bastos.ARC.Etape19.projection_efface_niveau_vide
