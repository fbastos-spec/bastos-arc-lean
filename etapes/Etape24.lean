/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 24 du plan : le gap est faux, parce qu'il n'a jamais existé. Logique pure.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  La logique (Russell, 1905). « Le roi de France est chauve » est faux, parce que le roi de
  France n'existe pas. « La distance du vide au premier niveau vaut Δ > 0 » présuppose un
  point d'où l'on mesure, le centre. Si ce point n'a pas d'adresse, l'énoncé est faux,
  quelle que soit la propriété qu'on lui prête.

  Les pièces :
  (a) `le_gap_est_faux` : sur une grille impaire (9, ou leur bloc L), le centre n'a pas
      d'adresse ; tout gap mesuré depuis le centre est faux, quel que soit P.
  (b) `sur_leur_bloc` : idem sur leur bloc, à chaque tour (pas_impair, étape 3).
  (c) `leur_reseau_occupe_le_centre` : leur réseau a une période multiple de 4
      (espace_pair, étape 3) ; le centre y a une adresse : ils l'ont occupé.
  (d) `leur_zero` : leur vide est posé à 0 par soustraction de lui-même (étape 17).
  Leur gap est mesuré depuis ce 0 posé sur un centre occupé ; dans la grille ARC, ce centre
  n'a pas d'adresse, et le gap mesuré depuis lui est faux.

  Rien n'est mis en hypothèse. Sol corrige les preuves, jamais les énoncés.
-/
import Etape3
import Etape17

noncomputable section
namespace Bastos.ARC.Etape24
open YangMills MeasureTheory Bastos.ARC.V4 YM YM.Cells

/-- (a) Le gap depuis le centre est faux : le centre n'a pas d'adresse. -/
theorem le_gap_est_faux (L : ℕ) (hL : L % 2 = 1) (P : ℕ → ℝ → Prop) :
    ¬ ∃ (a : ℕ) (Δ : ℝ), 2 * a = L ∧ 0 < Δ ∧ P a Δ := by
  rintro ⟨a, Δ, h, -, -⟩
  omega

/-- (a) Avec 9 : la grille ARC. -/
theorem le_gap_est_faux_neuf (P : ℕ → ℝ → Prop) :
    ¬ ∃ (a : ℕ) (Δ : ℝ), 2 * a = 9 ∧ 0 < Δ ∧ P a Δ :=
  le_gap_est_faux 9 rfl P

/-- (b) Sur leur bloc, à chaque tour. -/
theorem sur_leur_bloc (S : Schedule) (N : ℕ) (P : ℕ → ℝ → Prop) :
    ¬ ∃ (a : ℕ) (Δ : ℝ), 2 * a = (S.block N).val ∧ 0 < Δ ∧ P a Δ :=
  le_gap_est_faux _ (Nat.odd_iff.mp (Bastos.ARC.Etape3.pas_impair S N).1) P

/-- (c) Leur réseau occupe le centre : sa période est multiple de 4. -/
theorem centre_occupe (l : ℕ) (h4 : 4 ∣ l) (hl : 0 < l) : ∃ a, a < l ∧ 2 * a = l := by
  obtain ⟨k, rfl⟩ := h4
  exact ⟨2 * k, by omega, by omega⟩

theorem leur_reseau_occupe_le_centre (S : Schedule) (p : ℕ) :
    ∃ a, a < (S.period p).val ∧ 2 * a = (S.period p).val :=
  centre_occupe _ (Bastos.ARC.Etape3.espace_pair S p) (S.period p).pos

/-- (d) Leur zéro : le vide soustrait de lui-même (étape 17). -/
theorem leur_zero {g : GaugeGroup} {C : YM.Family g.core}
    (V : ∀ N p, VideTransfert C N p) (N p : ℕ) :
    sortieNorm V N p (V N p).omega =ᵐ[mu C N p] ((V N p).omega : _ → ℂ) :=
  Bastos.ARC.Etape17.vide_soustrait_de_lui_meme V N p

end Bastos.ARC.Etape24

#print axioms Bastos.ARC.Etape24.le_gap_est_faux
#print axioms Bastos.ARC.Etape24.le_gap_est_faux_neuf
#print axioms Bastos.ARC.Etape24.sur_leur_bloc
#print axioms Bastos.ARC.Etape24.leur_reseau_occupe_le_centre
#print axioms Bastos.ARC.Etape24.leur_zero
