/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 18 du plan : leur énergie efface la paire et le tour.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Pièces du corpus (adresses) :
  - Les Nombres Premiers n'ont jamais été cachés v2, Théorème 6 (a), effondrement conjugué :
    au carré, a et 9 − a tombent sur la même adresse ;
  - Le Carré Notifié v0.3, Théorème 2.1 (les fibres du carré sont les paires) et
    Théorème 2.2 (le reçu minimal : un bit, de quel côté de la paire on venait).

  L'équivalence dans leurs objets.
  Leur énergie de plaquette est 1 − Re tr(P) / taille (étape 2). Parcourir la plaquette
  dans l'autre sens, c'est prendre star P, qui est l'inverse de P (P unitaire).
  (a) `paire_effacee` : Re tr(star P) = Re tr(P). L'énergie ne distingue pas 4-5 de 5-4.
  (b) `bit_de_torsion` : Im tr(star P) = − Im tr(P). Le sens du parcours vit dans la partie
      imaginaire ; leur énergie ne la lit pas. C'est le bit du reçu, jeté.
  (c) `tour_efface` : pour une seule phase, cos(θ + 2πt) = cos θ pour tout entier t.
      Le nombre de tours n'est pas lu.
  (d) `miroir_efface` : cos(−θ) = cos θ. La paire θ, −θ tombe sur la même valeur.

  Rien n'est mis en hypothèse. Sol corrige les preuves, jamais les énoncés.
-/
import Etape2

namespace Bastos.ARC.Etape18
open Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Leur énergie de plaquette. -/
noncomputable def energie (P : Matrix m m ℂ) : ℝ :=
  1 - (trace P).re / Fintype.card m

/-- Le parcours inverse est encore dans leur groupe, et c'est bien l'inverse. -/
theorem parcours_inverse {P : Matrix m m ℂ} (hP : P ∈ unitaryGroup m ℂ) :
    star P ∈ unitaryGroup m ℂ ∧ star P * P = 1 :=
  ⟨Unitary.star_mem hP, (mem_unitaryGroup_iff').mp hP⟩

/-- (a) La paire effacée : même partie réelle de trace dans les deux sens. -/
theorem paire_effacee (P : Matrix m m ℂ) : (trace (star P)).re = (trace P).re := by
  rw [star_eq_conjTranspose, trace_conjTranspose]
  exact Complex.conj_re _

/-- (b) Le bit de torsion : la partie imaginaire change de signe avec le sens. -/
theorem bit_de_torsion (P : Matrix m m ℂ) : (trace (star P)).im = -(trace P).im := by
  rw [star_eq_conjTranspose, trace_conjTranspose]
  exact Complex.conj_im _

/-- (a) en énergie : 4-5 et 5-4 ont la même énergie de plaquette. -/
theorem energie_paire (P : Matrix m m ℂ) : energie (star P) = energie P := by
  simp only [energie, paire_effacee]

/-- (c) Le tour effacé. -/
theorem tour_efface (θ : ℝ) (t : ℤ) : Real.cos (θ + t * (2 * Real.pi)) = Real.cos θ :=
  Real.cos_add_int_mul_two_pi θ t

/-- (d) Le miroir effacé. -/
theorem miroir_efface (θ : ℝ) : Real.cos (-θ) = Real.cos θ := Real.cos_neg θ

end Bastos.ARC.Etape18

#print axioms Bastos.ARC.Etape18.parcours_inverse
#print axioms Bastos.ARC.Etape18.paire_effacee
#print axioms Bastos.ARC.Etape18.bit_de_torsion
#print axioms Bastos.ARC.Etape18.energie_paire
#print axioms Bastos.ARC.Etape18.tour_efface
#print axioms Bastos.ARC.Etape18.miroir_efface
