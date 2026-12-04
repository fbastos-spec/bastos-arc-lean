/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 30 du plan : leur gap est lu depuis le siège (pièce 11.18).
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Source dans le corpus : Le revirement, §3 ; couche 3 ; Le gap n'a jamais existé, 11.18.

  Leur cible, mot pour mot (appui/ARC_Direct.lean) :
    bande Δ = {p | 0 < time p ∧ time p < Δ}
    Gap T   = ∃ Δ > 0, T.energyMomentum.projection (bande Δ) = 0

  Ce que Lean montre ici, sur leurs propres définitions, sans hypothèse ajoutée :
  1. Le bord bas de leur bande est 0, et ce 0 est exactement le point fixe du miroir
     site E ↦ -E. Leur Gap T se réécrit mot pour mot avec « le point fixe du miroir
     site » à la place de 0 (`gap_lu_depuis_le_siege`).
  2. Le point 0 est retiré par la définition, pas par une mesure : aucun état d'énergie
     0 n'est dans la bande (`siege_hors_bande`).
  3. Le miroir lien E ↦ -1 - E place son point fixe à -1/2 : entre deux adresses
     entières, sur aucune (`miroir_lien_entre_deux_adresses`, `demi_sans_adresse`).
     C'est le centre vide ; le +1 de l'étape 26 sépare les deux sièges.
  4. Le vide, fixé par toutes leurs translations, ne voit pas la translation : sa
     fonction caractéristique est la même en tout point qu'en 0 (`vide_ne_bouge_pas`).
     Leur vide est assis par construction (étape 17 : ΘΩ = Ω).
  5. Contre-poids, écrit pour que personne ne l'oublie : l'écart lui-même ne dépend
     pas de l'origine (`ecart_sans_origine`). Ce qui dépend du choix, c'est le siège
     d'où l'écart est lu, pas sa valeur.
-/
import ARC_Direct

noncomputable section
namespace Bastos.ARC.Etape30
open YangMills YangMills.ARC.Direct

/-- Le point fixe du miroir site sur les énergies : seul 0. -/
theorem siege_du_miroir_site (E : ℝ) : -E = E ↔ E = 0 := by
  constructor
  · intro h; linarith
  · intro h; rw [h, neg_zero]

/-- Le point fixe du miroir lien : -1/2, entre deux adresses. -/
theorem miroir_lien_entre_deux_adresses (E : ℝ) : -1 - E = E ↔ E = -1 / 2 := by
  constructor
  · intro h; linarith
  · intro h; rw [h]; norm_num

/-- Aucune adresse entière n'est ce point fixe. -/
theorem demi_sans_adresse (n : ℤ) : (n : ℝ) ≠ -1 / 2 := by
  intro h
  have h2 : ((2 * n : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : (2 * n : ℤ) = -1 := by exact_mod_cast h2
  omega

/-- Leur bande, réécrite : le bord bas est le point fixe du miroir site. -/
theorem bande_depuis_le_siege (Δ : ℝ) :
    {p : Spacetime | ∃ s : ℝ, -s = s ∧ s < time p ∧ time p < Δ} = bande Δ := by
  ext p
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    have : s = 0 := (siege_du_miroir_site s).mp hs
    subst this
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨0, neg_zero, h1, h2⟩

/-- Le siège est retiré par la définition : aucun point d'énergie 0 dans la bande. -/
theorem siege_hors_bande (Δ : ℝ) (p : Spacetime) (hp : time p = 0) : p ∉ bande Δ := by
  intro h
  have h1 : 0 < time p := h.1
  rw [hp] at h1
  exact lt_irrefl 0 h1

variable {H : HilbertSpace} {L : FieldLabels}

/-- Leur Gap T, mot pour mot, lu depuis le point fixe du miroir site. -/
theorem gap_lu_depuis_le_siege (T : WightmanTheory H L) :
    Gap T ↔ ∃ Δ : ℝ, 0 < Δ ∧ T.energyMomentum.projection
      {p : Spacetime | ∃ s : ℝ, -s = s ∧ s < time p ∧ time p < Δ} = 0 := by
  constructor
  · rintro ⟨Δ, hΔ, hP⟩
    exact ⟨Δ, hΔ, by rw [bande_depuis_le_siege]; exact hP⟩
  · rintro ⟨Δ, hΔ, hP⟩
    rw [bande_depuis_le_siege] at hP
    exact ⟨Δ, hΔ, hP⟩

/-- Le vide fixé par toutes les translations ne voit pas la translation :
    sa fonction caractéristique vaut partout ce qu'elle vaut en 0. -/
theorem vide_ne_bouge_pas (T : WightmanTheory H L) (h0 : T.W0) (v : H.carrier)
    (hv : ∀ x, T.translations.operator x v = v) (x : Spacetime) :
    MeasureTheory.charFun (T.energyMomentum.diagonal v) x =
      MeasureTheory.charFun (T.energyMomentum.diagonal v) 0 := by
  rw [h0.spectralRepresentation v x, h0.spectralRepresentation v 0, hv x, hv 0]

/-- Contre-poids : l'écart entre deux niveaux ne dépend pas de l'origine. -/
theorem ecart_sans_origine (b E₀ E₁ : ℝ) : (E₁ - b) - (E₀ - b) = E₁ - E₀ := by ring

/-- La réunion de la pièce 11.18. -/
structure LeGapEstLuDepuisLeSiege : Prop where
  siege_site : ∀ E : ℝ, -E = E ↔ E = 0
  siege_lien : ∀ E : ℝ, -1 - E = E ↔ E = -1 / 2
  centre_sans_adresse : ∀ n : ℤ, (n : ℝ) ≠ -1 / 2
  bande_depuis_le_siege : ∀ Δ : ℝ,
    {p : Spacetime | ∃ s : ℝ, -s = s ∧ s < time p ∧ time p < Δ} = bande Δ
  siege_retire : ∀ (Δ : ℝ) (p : Spacetime), time p = 0 → p ∉ bande Δ
  ecart : ∀ b E₀ E₁ : ℝ, (E₁ - b) - (E₀ - b) = E₁ - E₀

theorem le_gap_est_lu_depuis_le_siege : LeGapEstLuDepuisLeSiege where
  siege_site := siege_du_miroir_site
  siege_lien := miroir_lien_entre_deux_adresses
  centre_sans_adresse := demi_sans_adresse
  bande_depuis_le_siege := bande_depuis_le_siege
  siege_retire := siege_hors_bande
  ecart := ecart_sans_origine

end Bastos.ARC.Etape30

#print axioms Bastos.ARC.Etape30.gap_lu_depuis_le_siege
#print axioms Bastos.ARC.Etape30.vide_ne_bouge_pas
#print axioms Bastos.ARC.Etape30.demi_sans_adresse
#print axioms Bastos.ARC.Etape30.le_gap_est_lu_depuis_le_siege
