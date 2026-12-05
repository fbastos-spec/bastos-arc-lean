/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 13 of the plan: the vacuum of the transfer is constructed. End of block 6 to 13.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Argument. For each (N, p), with β ≥ 0:
  - lambda0 := ‖Tr‖, positive by step 12a (`norm_pos_iff`);
  - omega := the positive vacuum w of step 12b, of norm 1;
  - eigen: output w = λ₀ w almost everywhere, by `Tr_apply` (step 7) and 12b;
  - dominates: ‖output f‖ ≤ λ₀ ‖f‖, by `Tr_apply` and `ContinuousLinearMap.le_opNorm`.
  The family V so constructed replaces, in the v5 chain (`ChaineNorm.lean`), the witness V
  that `resolution_norm` took as a hypothesis.
-/
import Etape12
import ChaineNorm

noncomputable section
namespace Bastos.ARC.Etape13
open YangMills MeasureTheory Bastos.ARC.V4

/-- The vacuum of the transfer, constructed at every spacing and every volume. -/
def builtVacuum {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (N p : ℕ) : TransferVacuum C N p := by
  let T := Bastos.ARC.Etape7.Tr C N p (hb N p)
  have h := Bastos.ARC.Etape12.positive_vacuum C N p (hb N p)
  let w := h.choose
  have hw := h.choose_spec
  refine
    { lambda0 := ‖T‖
      lambda0_pos := norm_pos_iff.mpr (Bastos.ARC.Etape12.transfer_ne_zero C N p (hb N p))
      omega := w
      omega_norm := hw.1
      eigen := ?_
      dominates := ?_ }
  · have hrep := (Bastos.ARC.Etape7.Tr_apply C N p (hb N p) w).symm
    have heig : T w = (‖T‖ : ℂ) • w := hw.2.2
    change output C N p w =ᵐ[mu C N p] ⇑(T w) at hrep
    rw [heig] at hrep
    exact hrep.trans (Lp.coeFn_smul (‖T‖ : ℂ) w)
  · intro f
    rw [← eLpNorm_congr_ae (Bastos.ARC.Etape7.Tr_apply C N p (hb N p) f), ← Lp.enorm_def,
      ofReal_norm]
    exact T.le_opENorm f

/-- Its eigenvalue is the norm of the transfer. -/
theorem builtVacuum_lambda {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (N p : ℕ) :
    (builtVacuum C hb N p).lambda0 = ‖Bastos.ARC.Etape7.Tr C N p (hb N p)‖ := by
  rfl

/-- The normalised chain with the constructed vacuum: V is no longer a hypothesis.
    The two beams, StepGuardNorm and ReadingsNorm, remain as named hypotheses. -/
theorem gap_with_built_vacuum {g : GaugeGroup} {C : YM.Family g.core}
    (hb : ∀ N p, 0 ≤ C.beta N p)
    (T : Hierarchy (wilsonFamily C)) {o : ℕ → ℕ} (ht : T.Properties o) {d : ℝ} (hd : 0 < d)
    (pas : StepGuardNorm (builtVacuum C hb) d)
    (ident : ReadingsNorm C (builtVacuum C hb) T.theory d) :
    YangMills.ARC.Direct.Gap T.theory :=
  gap_of_hierarchy_norm T ht (builtVacuum C hb) hd pas ident

-- French names kept as aliases (cited in the memoir and earlier documents).
alias videConstruit := builtVacuum
alias videConstruit_lambda := builtVacuum_lambda
alias gap_avec_vide_construit := gap_with_built_vacuum

end Bastos.ARC.Etape13

#print axioms Bastos.ARC.Etape13.builtVacuum_lambda
#print axioms Bastos.ARC.Etape13.gap_with_built_vacuum
