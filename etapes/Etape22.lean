/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 22 du plan : Wilson démonté. On ne remplace pas Wilson : on l'ouvre pour voir
  ce qu'il a jeté. Rétro-ingénierie (ARC).
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Pièces du corpus : Le Carré Notifié v0.3 (le carré scelle, le reçu est d'un bit) ;
  Nombres Premiers v2, Th 6 (a) (effondrement conjugué) ; n = 9 × tours + adresse.

  Ce que l'on trouve dans leur énergie de plaquette, pour une phase θ :
  (a) `wilson_est_un_carre` : 1 − cos θ = 2 · sin²(θ/2). Wilson est un carré : le carré du
      demi-angle. Le demi est là, au centre.
  (b) `demi_tour_retourne` : sin((θ + 2π)/2) = − sin(θ/2). Avant le carré, le demi-angle
      porte le tour : un tour de plus retourne son signe. C'est le bit.
  (c) `carre_jette_le_bit` : après le carré, θ et θ + 2π donnent la même énergie. Le bit du
      tour est jeté par le carré, exactement l'effondrement conjugué.
  (d) `wilson_sous_chaque_tour` : pour tout tour entier n, 1 − cos θ ≤ (θ + 2πn)²/2.
      Wilson est l'enveloppe basse de tous les tours (Villain les garde un par un) : il
      garde la valeur la plus basse et oublie de quel tour elle vient.

  Le trou de Wilson, donc : le signe du demi-angle (le bit du tour) et le compte des tours.
  Rien n'est mis en hypothèse. Sol corrige les preuves, jamais les énoncés.
-/
import Mathlib

namespace Bastos.ARC.Etape22

/-- (a) Wilson est le carré du demi-angle. -/
theorem wilson_est_un_carre (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul_eq_one_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith

/-- (b) Avant le carré, un tour retourne le demi-angle : le bit est là. -/
theorem demi_tour_retourne (θ : ℝ) :
    Real.sin ((θ + 2 * Real.pi) / 2) = - Real.sin (θ / 2) := by
  rw [show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring, Real.sin_add_pi]

/-- (c) Après le carré, le bit est jeté : même énergie un tour plus loin. -/
theorem carre_jette_le_bit (θ : ℝ) :
    2 * Real.sin ((θ + 2 * Real.pi) / 2) ^ 2 = 2 * Real.sin (θ / 2) ^ 2 := by
  rw [demi_tour_retourne, neg_sq]

/-- (c) Le bit existe : le demi-angle distingue θ de θ + 2π dès que sin(θ/2) ≠ 0. -/
theorem le_bit_existe (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    Real.sin ((θ + 2 * Real.pi) / 2) ≠ Real.sin (θ / 2) := by
  rw [demi_tour_retourne]
  intro e
  exact h (by linarith)

/-- (d) Wilson passe sous chaque tour : il garde le plus bas et oublie le tour. -/
theorem wilson_sous_chaque_tour (θ : ℝ) (n : ℤ) :
    1 - Real.cos θ ≤ (θ + n * (2 * Real.pi)) ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := θ + n * (2 * Real.pi))
  rw [Real.cos_add_int_mul_two_pi] at h
  linarith

end Bastos.ARC.Etape22

#print axioms Bastos.ARC.Etape22.wilson_est_un_carre
#print axioms Bastos.ARC.Etape22.demi_tour_retourne
#print axioms Bastos.ARC.Etape22.carre_jette_le_bit
#print axioms Bastos.ARC.Etape22.le_bit_existe
#print axioms Bastos.ARC.Etape22.wilson_sous_chaque_tour
