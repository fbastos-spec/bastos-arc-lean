/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 17 du plan : la soustraction trinitaire, et ce qu'ils en ont dérivé.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Source : The Trinitarian Subtraction (Bastos, mai 2026) : 1 − 1 ne donne pas 0,
  il libère un troisième terme, l'interface. La soustraction comptable (1 − 1 = 0) n'a
  aucun cas physique.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Leur geste (soustraction comptable). Ils divisent le transfert par la valeur du vide :
  sortieNorm = λ₀⁻¹ · sortie (PasNorm, Sol v5). En énergie, c'est E − E_vide. Le vide
  se soustrait de lui-même et tombe à 0 : ils ont posé une adresse dans le vide.
  (a) `vide_soustrait_de_lui_meme` : le transfert normalisé renvoie le vide sur lui-même.

  Ce qu'ils en dérivent. Une fois le vide posé à 0, le gap devient « la distance du
  premier niveau au 0 », une bande à payer, puis une limite à contrôler (la paroi, la
  montée : mes étapes hors plan). Tout cela dérive de l'adresse posée au centre.

  La soustraction trinitaire. Sur leur bloc impair L, une adresse a et son miroir L − a
  se soustraient : (L − a) − a = L − 2a. Le centre est vide, donc ce n'est jamais 0 :
  c'est un impair, au moins 1, le troisième terme libéré.
  (b) `jamais_zero` : la soustraction du miroir ne donne jamais 0.
  (c) `goulot` : au goulot (a = L/2, la paire 4-5 quand L = 9), elle libère exactement 1.
  Ce 1 est ce qu'ils appellent le gap : la relation obligée, un tour, pas une bande.

  Ce que Lean démontre ici : (a), (b), (c), chacun séparément. Que leur Δ spectral soit
  ce 1 du goulot est la lecture de l'auteur (L) ; la pièce qui l'écrit dans leurs
  objets est la suivante, et elle s'écrira comme une équivalence.
  Sol corrige les preuves (noms de lemmes, tactiques), jamais les énoncés.
-/
import Etape16
import PasNorm

noncomputable section
namespace Bastos.ARC.Etape17
open YangMills MeasureTheory Bastos.ARC.V4 YM YM.Cells

/-- (a) Leur soustraction comptable : le vide, divisé par sa propre valeur, revient
    sur lui-même. En énergie : E_vide − E_vide = 0. L'adresse posée dans le vide. -/
theorem vide_soustrait_de_lui_meme {g : GaugeGroup} {C : YM.Family g.core}
    (V : ∀ N p, VideTransfert C N p) (N p : ℕ) :
    sortieNorm V N p (V N p).omega =ᵐ[mu C N p] ((V N p).omega : _ → ℂ) := by
  have hl : ((V N p).lambda0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (V N p).lambda0_pos.ne'
  filter_upwards [(V N p).eigen] with x hx
  simp only [sortieNorm, hx, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]

/-- (b) La soustraction trinitaire sur leur bloc : adresse moins miroir n'est jamais 0. -/
theorem jamais_zero (L a : Nat) (hL : L % 2 = 1) (h2 : 2 * a ≤ L) :
    (L - a) - a = L - 2 * a ∧ (L - a) - a ≠ 0 ∧ ((L - a) - a) % 2 = 1 := by omega

/-- (c) Au goulot, elle libère exactement 1. -/
theorem goulot (L : Nat) (hL : L % 2 = 1) : (L - L / 2) - L / 2 = 1 := by omega

/-- Avec L = 9 : la paire 4-5, 5 − 4 = 1. -/
theorem goulot_neuf : (9 - 4) - 4 = 1 := rfl

/-- (b) et (c) sur leur bloc, à chaque tour N. -/
theorem sur_leur_bloc (S : Schedule) (N : ℕ) :
    ((S.block N).val - (S.block N).val / 2) - (S.block N).val / 2 = 1 ∧
    ∀ a, 2 * a ≤ (S.block N).val → ((S.block N).val - a) - a ≠ 0 := by
  have hL : (S.block N).val % 2 = 1 := Nat.odd_iff.mp (Bastos.ARC.Etape3.pas_impair S N).1
  exact ⟨goulot _ hL, fun a h2 => (jamais_zero _ a hL h2).2.1⟩

end Bastos.ARC.Etape17

#print axioms Bastos.ARC.Etape17.vide_soustrait_de_lui_meme
#print axioms Bastos.ARC.Etape17.jamais_zero
#print axioms Bastos.ARC.Etape17.goulot
#print axioms Bastos.ARC.Etape17.sur_leur_bloc
