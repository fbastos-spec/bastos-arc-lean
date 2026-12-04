/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 32 du plan : la fermeture à 9, leur quatrième axe, et leur carré.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Sources dans le corpus : Fourier est un ARC (v0.6, 10 nov. 2026), Th 2.1 (les rangées
  ×1 à ×8 font 1 à 8 tours de l'anneau, ×9 est immobile) et É 1b.2 (le cercle relu dans la
  langue de la droite). L'auteur, 3 décembre 2026 : « la limite du 3D est 9, la fermeture ».

  Ce que Lean montre, sans hypothèse ajoutée :
  1. Sur l'anneau de neuf, les harmoniques 1 à 8 tournent (`harmonique_tourne`) et la
     neuvième est immobile en tout point (`neuvieme_immobile`). La fermeture est un 9 qui
     ne bouge pas.
  2. Leur temps est la coordonnée `Fin.last 3`, l'axe posé après les trois
     (`temps_apres_les_trois`), et leur bande ne lit que cet axe : deux points de même
     temps sont ensemble dedans ou dehors, quelles que soient leurs trois coordonnées
     d'espace (`bande_ne_lit_que_le_temps`).
  3. Leur mesure spectrale est un carré : multiplier un état par une phase |c| = 1 ne
     change pas sa mesure (`phase_effacee`). C'est l'étape 22 (le carré jette le bit) sur
     leur propre `EnergyMomentumMeasure`.
-/
import BastosARC
import Etape31

noncomputable section
namespace Bastos.ARC.Etape32
open YangMills YangMills.ARC.Direct MeasureTheory Complex
open scoped ComplexConjugate

/-! ### 1. L'anneau de neuf : huit harmoniques tournent, la neuvième est la fermeture -/

/-- La neuvième harmonique est immobile : elle vaut 1 en chaque pas de l'anneau. -/
theorem neuvieme_immobile (n : ℤ) :
    Complex.exp (2 * Real.pi * I * (9 * n) / 9) = 1 := by
  have h : 2 * Real.pi * I * (9 * n) / 9 = n * (2 * Real.pi * I) := by ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- Les harmoniques 1 à 8 tournent : au premier pas, aucune ne revient sur elle-même. -/
theorem harmonique_tourne (a : ℕ) (h1 : 1 ≤ a) (h8 : a ≤ 8) :
    Complex.exp (2 * Real.pi * I * a / 9) ≠ 1 := by
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn' : ((a : ℂ) / 9) * (2 * Real.pi * I) = (n : ℂ) * (2 * Real.pi * I) := by
    rw [← hn]; ring
  have h : (a : ℂ) / 9 = n := mul_right_cancel₀ hpi hn'
  have h2 : (a : ℂ) = 9 * n := by rw [← h]; ring
  have h3 : ((a : ℤ) : ℂ) = ((9 * n : ℤ) : ℂ) := by push_cast; exact h2
  have h4 : (a : ℤ) = 9 * n := by exact_mod_cast h3
  omega

/-! ### 2. Leur temps : l'axe après les trois -/

/-- Leur axe du temps est le quatrième, d'indice 3, posé après les trois axes d'espace. -/
theorem temps_apres_les_trois : (timeAxis : Fin 4).val = 3 := rfl

/-- Leur `time` est la lecture de cette seule coordonnée. -/
theorem temps_est_le_dernier_axe (x : Spacetime) : time x = x (Fin.last 3) := rfl

/-- Leur bande ne lit que le temps : les trois coordonnées d'espace n'y entrent pas. -/
theorem bande_ne_lit_que_le_temps (Δ : ℝ) (p q : Spacetime) (h : time p = time q) :
    p ∈ bande Δ ↔ q ∈ bande Δ := by
  show (0 < time p ∧ time p < Δ) ↔ (0 < time q ∧ time q < Δ)
  rw [h]

/-! ### 3. Leur mesure spectrale est un carré : la phase est jetée -/

variable {H : HilbertSpace} {L : FieldLabels}

/-- Pour toute phase |c| = 1, l'état c·v et l'état v ont la même mesure spectrale. -/
theorem phase_effacee (T : WightmanTheory H L) (v : H.carrier) (c : ℂ) (hc : ‖c‖ = 1) :
    T.energyMomentum.diagonal (c • v) = T.energyMomentum.diagonal v := by
  ext B hB
  have h1 := T.energyMomentum.diagonalIdentity hB (c • v)
  have h2 := T.energyMomentum.diagonalIdentity hB v
  have hcc : conj c * c = 1 := by
    rw [Complex.conj_mul', hc]; norm_num
  have hC : ((T.energyMomentum.diagonal (c • v)).real B : ℂ) =
      ((T.energyMomentum.diagonal v).real B : ℂ) := by
    rw [h1, h2, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hcc, one_mul]
  have hR : (T.energyMomentum.diagonal (c • v)).real B =
      (T.energyMomentum.diagonal v).real B := by exact_mod_cast hC
  rw [measureReal_def, measureReal_def] at hR
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hR

/-! ### La réunion -/

structure LaFermetureEtLeurCarre : Prop where
  neuvieme_immobile : ∀ n : ℤ, Complex.exp (2 * Real.pi * I * (9 * n) / 9) = 1
  huit_tournent : ∀ a : ℕ, 1 ≤ a → a ≤ 8 → Complex.exp (2 * Real.pi * I * a / 9) ≠ 1
  temps_apres_les_trois : (timeAxis : Fin 4).val = 3
  bande_ne_lit_que_le_temps : ∀ (Δ : ℝ) (p q : Spacetime),
    time p = time q → (p ∈ bande Δ ↔ q ∈ bande Δ)

theorem la_fermeture_et_leur_carre : LaFermetureEtLeurCarre where
  neuvieme_immobile := neuvieme_immobile
  huit_tournent := harmonique_tourne
  temps_apres_les_trois := temps_apres_les_trois
  bande_ne_lit_que_le_temps := bande_ne_lit_que_le_temps

end Bastos.ARC.Etape32

#print axioms Bastos.ARC.Etape32.neuvieme_immobile
#print axioms Bastos.ARC.Etape32.harmonique_tourne
#print axioms Bastos.ARC.Etape32.bande_ne_lit_que_le_temps
#print axioms Bastos.ARC.Etape32.phase_effacee
#print axioms Bastos.ARC.Etape32.la_fermeture_et_leur_carre
