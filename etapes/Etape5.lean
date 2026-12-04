/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 5 du plan : la réunion. Leur construction a la forme ARC, en un seul énoncé.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.
  Reprend les étapes 1 à 4, acceptées par Lean le 3 décembre 2026.
-/
import Etape1
import Etape2
import Etape3
import Etape4

noncomputable section
namespace Bastos.ARC.Etape5
open YangMills YM YM.Lattice YM.Cells YM.Pressure

/-- La forme ARC d'une construction : la torsion, le centre vide, le siège, le miroir,
    les tours impairs, l'espace pair, l'adresse qui revient. -/
structure FormeARC (g : GaugeGroup) (G : Gauge) (S : Schedule) : Prop where
  torsion : ∃ X ∈ g.lieAlgebra, ∃ Y ∈ g.lieAlgebra, X * Y ≠ Y * X
  centre : ∀ l : ℕ, 2 ∣ l → ∀ s x : ZMod l, 2 * s ≠ 2 * x + 1
  siege : ∀ {m : Type} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ),
    P ∈ Matrix.unitaryGroup m ℂ → ((Matrix.trace P).re = Fintype.card m ↔ P = 1)
  miroir : ∀ {n : Side} (C : Cut n), C.kind = .link → ∀ {x}, x ∈ C.sector → C.reflect x ∉ C.sector
  tours : ∀ m, Odd (S.block m).val ∧ 3 ≤ (S.block m).val
  espace : ∀ p, 4 ∣ (S.period p).val
  adresse : ∀ (a x : ℝ) (L : Side),
    Bastos.ARC.Etape4.lam G.slopeConstant (a / (L.val : ℝ)) (betaF G x L) = Bastos.ARC.Etape4.lam G.slopeConstant a x

/-- La réunion : tout groupe simple, avec leur pente et leur calendrier, a la forme ARC. -/
theorem forme_ARC {g : GaugeGroup} (hg : g.IsSimple) {G : Gauge} (hG : G.Simple) (S : Schedule) :
    FormeARC g G S where
  torsion := Bastos.ARC.Etape1.torsion_dans_simple hg
  centre := Bastos.ARC.Etape1.centre_de_face_vide
  siege := fun P hP => Bastos.ARC.Etape2.siege_iff hP
  miroir := fun C h _ hx => Bastos.ARC.Etape3.miroir_sans_siege C h hx
  tours := Bastos.ARC.Etape3.pas_impair S
  espace := Bastos.ARC.Etape3.espace_pair S
  adresse := Bastos.ARC.Etape4.adresse_revient hG

end Bastos.ARC.Etape5

#print axioms Bastos.ARC.Etape5.forme_ARC
