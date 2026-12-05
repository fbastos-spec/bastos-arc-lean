/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
import Transfert
noncomputable section
namespace Bastos.ARC.V4
open YangMills YM.Slice MeasureTheory
open scoped ENNReal
variable {g : GaugeGroup}
abbrev mu (C : YM.Family g.core) (N p : ℕ) := trans (C.side N p) g.core YM.timeAxis
abbrev States (C : YM.Family g.core) (N p : ℕ) := Lp ℂ 2 (mu C N p)
def output (C : YM.Family g.core) (N p : ℕ) (f : States C N p) :=
  Bastos.ARC.Transfert.transferOp (a := YM.timeAxis) (C.beta N p) (f : _ → ℂ)
def centre (C : YM.Family g.core) (N p : ℕ) (f : States C N p) : Prop :=
  ∫ x, f x ∂(mu C N p) = 0
def contraction (C : YM.Family g.core) (N p : ℕ) : ℝ≥0∞ :=
  ⨆ (f : States C N p) (_ : centre C N p f), eLpNorm (output C N p f) 2 (mu C N p) / ‖f‖ₑ

/-- Real reading for a finite, strictly positive contraction factor. -/
def stepEnergy (a q : ℝ) := Real.log (1 / q) / a

theorem energy_iff {a q d : ℝ} (ha : 0 < a) (hq : 0 < q) :
    d ≤ stepEnergy a q ↔ q ≤ 1 / Real.exp (d*a) := by
  rw [stepEnergy, le_div_iff₀ ha, ← Real.exp_le_exp, Real.exp_log (one_div_pos.mpr hq),
    le_div_iff₀ hq, le_div_iff₀ (Real.exp_pos _), mul_comm q]

def StepGuard (C : YM.Family g.core) (d : ℝ) : Prop :=
  ∀ N p (f : States C N p), centre C N p f →
    eLpNorm (output C N p f) 2 (mu C N p) ≤ ENNReal.ofReal (1 / Real.exp (d*C.S.a N)) * ‖f‖ₑ

theorem stepGuard_iff (C : YM.Family g.core) (d : ℝ) :
    StepGuard C d ↔ ∀ N p, contraction C N p ≤ ENNReal.ofReal (1 / Real.exp (d*C.S.a N)) := by
  unfold StepGuard contraction
  simp only [iSup_le_iff]
  constructor <;> intro h N p f hf
  · exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl (by finiteness))).mpr (h N p f hf)
  · exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl (by finiteness))).mp (h N p f hf)

#print axioms energy_iff
#print axioms stepGuard_iff
-- French names kept as aliases (cited in the memoir and earlier documents).
alias Etat := States
alias sortie := output
alias energiePas := stepEnergy
alias energie_iff := energy_iff
alias PasGarde := StepGuard
alias pasGarde_iff := stepGuard_iff

end Bastos.ARC.V4
