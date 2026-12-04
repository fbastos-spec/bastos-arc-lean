/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 26 du plan : leurs deux miroirs, et le +1 qui les sépare.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Adresses dans la bibliothèque de l'auteur :
  - ETAT_Yang_Mills_2026-12-01, couche 3, le repli : t ↔ 9 − t, sans tranche fixe ;
    deux plans, entre 4 et 5 et entre 8 et 1 ;
  - Yang_Mills_le_revirement_2026-12-02, §3 : leur origine par `ZMod.valMinAbs` pose le 0
    sur un site, à la place du centre vide 4,5 ;
  - règle de l'auteur : le 0 et le + 1 (« il ne s'ajoute jamais, il revient »).

  Leur code (Cut.lean, `reflect_here`, relevé par Sol) : en coordonnée centrée r,
  - la coupe site agit par r ↦ −r ;
  - la coupe link agit par r ↦ −1 − r.
  (a) `miroir_site_occupe` : r ↦ −r a deux points fixes, 0 et 2k : le centre occupé.
  (b) `miroir_lien_vide` : r ↦ −1 − r n'a aucun point fixe : c'est le repli de l'auteur,
      sans tranche fixe, le centre vide.
  (c) `le_plus_un` : −1 − r = (−r) − 1. Les deux miroirs diffèrent d'une unité. Le +1
      décide si le centre est vide ou occupé. Leur vide est posé au point fixe du miroir
      site, le 0 (étapes 17, 25) ; le miroir lien, celui de l'auteur, n'en a pas.

  Rien n'est mis en hypothèse. Sol corrige les preuves, jamais les énoncés.
-/
import Etape1
import Etape25

namespace Bastos.ARC.Etape26

/-- (a) Le miroir site : deux points fixes, 0 et le point opposé. -/
theorem miroir_site_occupe (k : ℕ) (hk : 0 < k) :
    -(0 : ZMod (4 * k)) = 0 ∧ ∃ c : ZMod (4 * k), c ≠ 0 ∧ -c = c :=
  ⟨neg_zero, Bastos.ARC.Etape25.leur_site_deux_centres k hk⟩

/-- (b) Le miroir lien : aucun point fixe. Le centre est vide. -/
theorem miroir_lien_vide (l : ℕ) (hl : 2 ∣ l) (r : ZMod l) : -1 - r ≠ r := by
  intro h
  apply Bastos.ARC.Etape1.centre_de_face_vide l hl r (-1)
  linear_combination -h

/-- (b) sur leur période 4k. -/
theorem miroir_lien_vide_periode (k : ℕ) (r : ZMod (4 * k)) : -1 - r ≠ r :=
  miroir_lien_vide (4 * k) ⟨2 * k, by ring⟩ r

/-- (c) Le +1 sépare les deux miroirs. -/
theorem le_plus_un {R : Type*} [Ring R] (r : R) : -1 - r = (-r) - 1 := by abel

open YM.Lattice YM.Cells

/-- Un site est fixé par la coupe site exactement quand sa coordonnée centrée est fixe. -/
theorem raccord_site {n : Side} (C : Cut n) (h : C.kind = .site) (x : Site n) :
    C.reflect x = x ↔ -(x C.pos - C.baseLine) = x C.pos - C.baseLine := by
  have formule : C.reflect x C.pos - C.baseLine = -(x C.pos - C.baseLine) := by
    rw [C.reflect_here, h]
    simp only [Kind.shift, Nat.cast_zero, sub_zero]
    ring
  constructor
  · intro hx
    rw [← formule, hx]
  · intro hr
    funext a
    by_cases ha : a = C.pos
    · subst a
      exact sub_left_inj.mp (formule.trans hr)
    · exact C.reflect_there x ha

/-- La coupe lien déplace chaque site, quelle que soit la ligne de base. -/
theorem raccord_lien {n : Side} (C : Cut n) (h : C.kind = .link) (x : Site n) :
    C.reflect x ≠ x := by
  have formule : C.reflect x C.pos - C.baseLine = -1 - (x C.pos - C.baseLine) := by
    rw [C.reflect_here, h]
    simp only [Kind.shift, Nat.cast_one]
    ring
  intro hx
  rw [hx] at formule
  exact miroir_lien_vide n.val ⟨C.half.val, C.even⟩ _ formule.symm

end Bastos.ARC.Etape26

#print axioms Bastos.ARC.Etape26.miroir_site_occupe
#print axioms Bastos.ARC.Etape26.miroir_lien_vide
#print axioms Bastos.ARC.Etape26.miroir_lien_vide_periode
#print axioms Bastos.ARC.Etape26.le_plus_un
#print axioms Bastos.ARC.Etape26.raccord_site
#print axioms Bastos.ARC.Etape26.raccord_lien
