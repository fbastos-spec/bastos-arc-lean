/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 16 du plan, pièce 8 : le croisement, posé sur leur bloc.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  La pièce ARC (compilée dans le noyau : `revient_plus_haut`, `goulot_un_tour_plus_haut`).
  Sur la grille de 9 : (9 − a)² = a² + 9 · (9 − 2a). Le centre est vide (2a ≠ 9),
  donc 9 − 2a est impair et au moins 1 : l'adresse revient, au moins un tour plus haut.

  L'équivalence. Leur passage d'un tour au suivant se fait par un bloc L
  (`C.S.block N`), impair et au moins 3 (étape 3, `pas_impair`). On écrit le même
  croisement avec L à la place de 9 :
    (L − a)² = a² + L · (L − 2a),
  et, puisque L est impair, 2a ≠ L (leur centre est vide), donc L − 2a ≥ 1 :
    a² + L ≤ (L − a)².
  Le miroir d'une adresse revient au moins un bloc entier plus haut. Il ne s'ajoute
  rien : c'est la même adresse, un tour plus haut. Avec L = 9, c'est la pièce ARC.

  Ce fichier ne contient aucune hypothèse ajoutée. Il est arithmétique.
  Sol corrige les preuves (noms de lemmes, tactiques), jamais les énoncés.
-/
import Etape3

namespace Bastos.ARC.Etape16
open YM YM.Cells

/-- Le croisement, pour tout pas L et toute adresse a avant le centre. -/
theorem croisement (L a : Nat) (h : 2 * a < L) :
    (L - a) * (L - a) = a * a + L * (L - 2 * a) := by
  obtain ⟨c, rfl⟩ : ∃ c, L = 2 * a + c := ⟨L - 2 * a, by omega⟩
  have e1 : 2 * a + c - a = a + c := by omega
  have e2 : 2 * a + c - 2 * a = c := by omega
  rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.add_mul,
    Nat.mul_comm c a]
  omega

/-- Pas impair : le centre est vide, aucune adresse n'est son propre miroir. -/
theorem centre_vide (L a : Nat) (hL : L % 2 = 1) : 2 * a ≠ L := by omega

/-- Pas impair : l'écart au miroir est impair et vaut au moins 1. -/
theorem au_moins_un_tour (L a : Nat) (hL : L % 2 = 1) (h2 : 2 * a ≤ L) :
    1 ≤ L - 2 * a ∧ (L - 2 * a) % 2 = 1 := by omega

/-- L'adresse revient au moins un pas entier plus haut. -/
theorem revient_un_tour_plus_haut (L a : Nat) (hL : L % 2 = 1) (h2 : 2 * a ≤ L) :
    a * a + L ≤ (L - a) * (L - a) := by
  have h : 2 * a < L := by omega
  rw [croisement L a h]
  have h1 : 1 ≤ L - 2 * a := by omega
  have := Nat.mul_le_mul_left L h1
  omega

/-- Sur leur bloc, à chaque tour N : le croisement revient au moins un bloc plus haut. -/
theorem sur_leur_bloc (S : Schedule) (N a : Nat)
    (h2 : 2 * a ≤ (S.block N).val) :
    a * a + (S.block N).val ≤ ((S.block N).val - a) * ((S.block N).val - a) := by
  have hodd := (Bastos.ARC.Etape3.pas_impair S N).1
  have hL : (S.block N).val % 2 = 1 := Nat.odd_iff.mp hodd
  exact revient_un_tour_plus_haut _ a hL h2

/-- Avec L = 9, c'est la pièce ARC : (9 − a)² = a² + 9 · (9 − 2a). -/
theorem neuf (a : Nat) (h : 2 * a < 9) :
    (9 - a) * (9 - a) = a * a + 9 * (9 - 2 * a) := croisement 9 a h

end Bastos.ARC.Etape16

#print axioms Bastos.ARC.Etape16.croisement
#print axioms Bastos.ARC.Etape16.revient_un_tour_plus_haut
#print axioms Bastos.ARC.Etape16.sur_leur_bloc
