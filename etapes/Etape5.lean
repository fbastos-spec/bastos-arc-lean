/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 5 of the plan: the union. Their construction has the ARC form, in a single statement.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.
  Takes up steps 1 to 4, accepted by Lean on 3 December 2026.
-/
import Etape1
import Etape2
import Etape3
import Etape4

noncomputable section
namespace Bastos.ARC.Etape5
open YangMills YM YM.Lattice YM.Cells YM.Pressure

/-- The ARC form of a construction: torsion, empty centre, seat, mirror,
    odd turns, even space, returning address. -/
structure ARCForm (g : GaugeGroup) (G : Gauge) (S : Schedule) : Prop where
  torsion : ∃ X ∈ g.lieAlgebra, ∃ Y ∈ g.lieAlgebra, X * Y ≠ Y * X
  centre : ∀ l : ℕ, 2 ∣ l → ∀ s x : ZMod l, 2 * s ≠ 2 * x + 1
  seat : ∀ {m : Type} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ),
    P ∈ Matrix.unitaryGroup m ℂ → ((Matrix.trace P).re = Fintype.card m ↔ P = 1)
  mirror : ∀ {n : Side} (C : Cut n), C.kind = .link → ∀ {x}, x ∈ C.sector → C.reflect x ∉ C.sector
  turns : ∀ m, Odd (S.block m).val ∧ 3 ≤ (S.block m).val
  space : ∀ p, 4 ∣ (S.period p).val
  address : ∀ (a x : ℝ) (L : Side),
    Bastos.ARC.Etape4.lam G.slopeConstant (a / (L.val : ℝ)) (betaF G x L) = Bastos.ARC.Etape4.lam G.slopeConstant a x

/-- The union: every simple group, with their slope and their schedule, has the ARC form. -/
theorem ARC_form {g : GaugeGroup} (hg : g.IsSimple) {G : Gauge} (hG : G.Simple) (S : Schedule) :
    ARCForm g G S where
  torsion := Bastos.ARC.Etape1.torsion_in_simple hg
  centre := Bastos.ARC.Etape1.face_centre_empty
  seat := fun P hP => Bastos.ARC.Etape2.seat_iff hP
  mirror := fun C h _ hx => Bastos.ARC.Etape3.mirror_without_seat C h hx
  turns := Bastos.ARC.Etape3.odd_step S
  space := Bastos.ARC.Etape3.even_space S
  address := Bastos.ARC.Etape4.address_returns hG

-- French names kept as aliases (cited in the memoir and earlier documents).
alias FormeARC := ARCForm
alias forme_ARC := ARC_form

end Bastos.ARC.Etape5

#print axioms Bastos.ARC.Etape5.ARC_form
