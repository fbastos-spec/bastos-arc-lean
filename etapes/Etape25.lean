/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 25 du plan : le 0 du 9 et le 4,5 sont le même, à deux niveaux.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Pièce du corpus : la figure fondamentale. Le cercle est le 9, la clôture ; son centre
  est 4,5, la moitié du 9 ; les huit positions sont sur le cercle. Le miroir est
  a ↦ 9 − a ; son point fixe est le centre.

  Le lien que Sol a demandé, écrit dans leurs objets : leur 0 est le point fixe de leur
  miroir. Quand on écrit le 9 comme 0, le miroir a ↦ 9 − a devient a ↦ −a, et son point
  fixe passe du centre (4,5, sans adresse) à 0 (une adresse). Le 0 du 9 et le 4,5 sont
  le même point : le centre, rabattu sur la clôture.
  (a) `miroir_sans_point_fixe` : dans la grille, a + a = 9 n'a pas de solution entière ;
      le centre du miroir n'a pas d'adresse.
  (b) `neuf_ecrit_zero` : le 9 écrit comme 0 (Fin 9 = ZMod 9), −a = a exactement en a = 0 ;
      le centre du miroir est devenu le 0.
  (c) `leur_site_deux_centres` : sur leur site ZMod l, avec l multiple de 4 (étape 3),
      −c = c a deux solutions, 0 et le point opposé, c ≠ 0 : le centre a une adresse, et le
      0 en est une autre. Leur réseau loge le centre deux fois.
  (d) leur vide est posé à 0 (étape 17), c'est-à-dire au point fixe de leur miroir.
  Leur gap se mesure donc depuis le centre rabattu ; dans la grille, ce centre n'a pas
  d'adresse (étape 24).

  Rien n'est mis en hypothèse. Sol corrige les preuves, jamais les énoncés.
-/
import Etape24

noncomputable section
namespace Bastos.ARC.Etape25
open YM YM.Cells

/-- (a) Le centre du miroir de la grille n'a pas d'adresse. -/
theorem miroir_sans_point_fixe : ¬ ∃ a : ℕ, a + a = 9 := by
  rintro ⟨a, h⟩; omega

/-- (b) Le 9 écrit comme 0 : le point fixe du miroir devient le 0. -/
theorem neuf_ecrit_zero : ∀ a : ZMod 9, -a = a ↔ a = 0 := by decide

/-- (c) Sur leur site de période 4k : le miroir a un point fixe non nul, le centre. -/
theorem leur_site_deux_centres (k : ℕ) (hk : 0 < k) :
    ∃ c : ZMod (4 * k), c ≠ 0 ∧ -c = c := by
  haveI : NeZero (4 * k) := ⟨by omega⟩
  refine ⟨((2 * k : ℕ) : ZMod (4 * k)), ?_, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  · rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add,
      show 2 * k + 2 * k = 4 * k by omega, ZMod.natCast_self]

/-- (c) sur leur calendrier : la période est 4k (étape 3, espace_pair). -/
theorem sur_leur_periode (S : Schedule) (p : ℕ) :
    ∃ k, 0 < k ∧ (S.period p).val = 4 * k ∧
      ∃ c : ZMod (4 * k), c ≠ 0 ∧ -c = c := by
  obtain ⟨k, hk⟩ := Bastos.ARC.Etape3.espace_pair S p
  have hpos := (S.period p).pos
  refine ⟨k, by omega, hk, leur_site_deux_centres k (by omega)⟩

end Bastos.ARC.Etape25

#print axioms Bastos.ARC.Etape25.miroir_sans_point_fixe
#print axioms Bastos.ARC.Etape25.neuf_ecrit_zero
#print axioms Bastos.ARC.Etape25.leur_site_deux_centres
#print axioms Bastos.ARC.Etape25.sur_leur_periode
