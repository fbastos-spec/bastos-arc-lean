/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
import Transfert
noncomputable section
namespace Bastos.ARC.V4
open YangMills YM.Slice MeasureTheory
open scoped ENNReal
variable {g : GaugeGroup}
abbrev mu (C : YM.Family g.core) (N p : ℕ) := trans (C.side N p) g.core YM.timeAxis
abbrev Etat (C : YM.Family g.core) (N p : ℕ) := Lp ℂ 2 (mu C N p)
def sortie (C : YM.Family g.core) (N p : ℕ) (f : Etat C N p) :=
  Bastos.ARC.Transfert.transfert (a := YM.timeAxis) (C.beta N p) (f : _ → ℂ)
def centre (C : YM.Family g.core) (N p : ℕ) (f : Etat C N p) : Prop :=
  ∫ x, f x ∂(mu C N p) = 0
def contraction (C : YM.Family g.core) (N p : ℕ) : ℝ≥0∞ :=
  ⨆ (f : Etat C N p) (_ : centre C N p f), eLpNorm (sortie C N p f) 2 (mu C N p) / ‖f‖ₑ

/-- Lecture réelle pour un facteur de contraction fini et strictement positif. -/
def energiePas (a q : ℝ) := Real.log (1 / q) / a

theorem energie_iff {a q d : ℝ} (ha : 0 < a) (hq : 0 < q) :
    d ≤ energiePas a q ↔ q ≤ 1 / Real.exp (d*a) := by
  rw [energiePas, le_div_iff₀ ha, ← Real.exp_le_exp, Real.exp_log (one_div_pos.mpr hq),
    le_div_iff₀ hq, le_div_iff₀ (Real.exp_pos _), mul_comm q]

def PasGarde (C : YM.Family g.core) (d : ℝ) : Prop :=
  ∀ N p (f : Etat C N p), centre C N p f →
    eLpNorm (sortie C N p f) 2 (mu C N p) ≤ ENNReal.ofReal (1 / Real.exp (d*C.S.a N)) * ‖f‖ₑ

theorem pasGarde_iff (C : YM.Family g.core) (d : ℝ) :
    PasGarde C d ↔ ∀ N p, contraction C N p ≤ ENNReal.ofReal (1 / Real.exp (d*C.S.a N)) := by
  unfold PasGarde contraction
  simp only [iSup_le_iff]
  constructor <;> intro h N p f hf
  · exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl (by finiteness))).mpr (h N p f hf)
  · exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl (by finiteness))).mp (h N p f hf)

#print axioms energie_iff
#print axioms pasGarde_iff
end Bastos.ARC.V4
