/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 27 du plan : le spectre est faux.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Adresses dans la bibliothèque de l'auteur :
  - ARC_Jauge_Artefacts_2026-12-02 : `helice_unique` (sur l'hélice, chaque état a une
    adresse (tour, adresse) unique, un seul chemin), `modulo_cree_multiplicite`,
    `fibre_infinie` (chaque classe masque une fibre infinie d'états distincts) ;
  - Registre des Erreurs R.70 : la règle de Born, le carré silencieux, projection sans reçu ;
    R.73 : l'opérateur imposé à une structure géométrique ;
  - Le Carré Notifié v0.3, Th 2.1 et 2.2 : les fibres du carré sont les paires ; le reçu.

  Ce qu'est un spectre : la liste des valeurs que la lecture donne aux états. Il est faux
  quand une seule valeur couvre des états distincts sans reçu : il ne dit plus quel état
  il nomme. Lean démontre, sur leur lecture :
  (a) `fibre_infinie_wilson` : chaque valeur de leur énergie de plaquette est donnée à une
      infinité d'angles distincts (un par tour). Le spectre efface le tour.
  (b) `paire_meme_valeur` : la plaquette et son parcours inverse ont la même valeur
      (étape 18). Le spectre efface le côté de la paire.
  (c) `niveau_meme_image` : deux vides de niveaux différents donnent la même image après
      soustraction (étape 19). Le spectre efface le niveau du vide.
  (d) `helice_unique` (bibliothèque) : sur l'hélice ARC, n = 9 × tour + adresse, chaque
      état a une adresse unique. La relation ne confond rien ; c'est la lecture qui confond.

  Rien n'est mis en hypothèse. Sol corrige les preuves, jamais les énoncés.
-/
import Etape18
import Etape19

noncomputable section
namespace Bastos.ARC.Etape27

/-- (a) Une valeur de leur énergie couvre une infinité d'angles distincts, un par tour. -/
theorem fibre_infinie_wilson (θ : ℝ) :
    {φ : ℝ | 1 - Real.cos φ = 1 - Real.cos θ}.Infinite := by
  have hinj : Function.Injective (fun n : ℤ => θ + n * (2 * Real.pi)) := by
    intro a b h
    have h' := add_left_cancel h
    have := mul_right_cancel₀ (mul_pos two_pos Real.pi_pos).ne' h'
    exact_mod_cast this
  exact Set.infinite_of_injective_forall_mem hinj
    (fun n => by simp only [Set.mem_setOf_eq, Real.cos_add_int_mul_two_pi])

/-- (a) La lecture n'est pas injective : deux tours distincts, une même valeur. -/
theorem lecture_non_injective :
    ¬ Function.Injective (fun φ : ℝ => 1 - Real.cos φ) := by
  intro h
  have e := h (show 1 - Real.cos 0 = 1 - Real.cos (0 + (1 : ℤ) * (2 * Real.pi)) by
    rw [Real.cos_add_int_mul_two_pi])
  have : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  simp at e

/-- (b) La paire : même valeur dans les deux sens. -/
theorem paire_meme_valeur {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ) :
    Bastos.ARC.Etape18.energie (star P) = Bastos.ARC.Etape18.energie P :=
  Bastos.ARC.Etape18.energie_paire P

/-- (c) Le niveau du vide : même image pour deux niveaux. -/
theorem niveau_meme_image (E1 E2 : ℝ) :
    Bastos.ARC.Etape19.H_eff E1 E1 = Bastos.ARC.Etape19.H_eff E2 E2 :=
  (Bastos.ARC.Etape19.projection_efface_niveau_vide E1 E2 0).2

/-! (d) L'hélice ARC (bibliothèque, ARC_Jauge_Artefacts_2026-12-02). -/

/-- Racine dans {1, …, 9} : la clôture 9 n'est jamais écrasée en 0. -/
def dr (n : ℕ) : ℕ := if n % 9 = 0 then 9 else n % 9

/-- Le tour : la mémoire entière du chemin. -/
def tour (n : ℕ) : ℕ := (n - 1) / 9

/-- Sur l'hélice, chaque état a une adresse (tour, dr) unique : un seul chemin. -/
theorem helice_unique (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ht : tour m = tour n) (hd : dr m = dr n) : m = n := by
  have hm' : m = 9 * tour m + dr m := by unfold tour dr; split_ifs <;> omega
  have hn' : n = 9 * tour n + dr n := by unfold tour dr; split_ifs <;> omega
  omega

/-- La réunion : le spectre est faux. -/
structure LeSpectreEstFaux : Prop where
  tour_efface : ∀ θ : ℝ, {φ : ℝ | 1 - Real.cos φ = 1 - Real.cos θ}.Infinite
  non_injectif : ¬ Function.Injective (fun φ : ℝ => 1 - Real.cos φ)
  paire_effacee : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ),
    Bastos.ARC.Etape18.energie (star P) = Bastos.ARC.Etape18.energie P
  niveau_efface : ∀ E1 E2 : ℝ, Bastos.ARC.Etape19.H_eff E1 E1 = Bastos.ARC.Etape19.H_eff E2 E2
  helice_sans_confusion : ∀ m n : ℕ, 0 < m → 0 < n →
    tour m = tour n → dr m = dr n → m = n

theorem le_spectre_est_faux : LeSpectreEstFaux where
  tour_efface := fibre_infinie_wilson
  non_injectif := lecture_non_injective
  paire_effacee := fun _ P => paire_meme_valeur P
  niveau_efface := niveau_meme_image
  helice_sans_confusion := helice_unique

end Bastos.ARC.Etape27

#print axioms Bastos.ARC.Etape27.fibre_infinie_wilson
#print axioms Bastos.ARC.Etape27.lecture_non_injective
#print axioms Bastos.ARC.Etape27.helice_unique
#print axioms Bastos.ARC.Etape27.le_spectre_est_faux
