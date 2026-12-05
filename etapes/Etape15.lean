/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 15 of the plan: the beam through the ascent of level.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0. The ascent of level is the
  author's layer 5 (ETAT_Yang_Mills_2026-12-01, hypothesis H): « the previous one pushes
  on the next; it never adds, it returns, one turn higher ».
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  What the step proves: a reduction, with nothing assumed on the quiet. StepGuardNorm,
  uniform in spacing and volume, follows from two named statements:
   - the wall: at the first turn, the contraction off the vacuum is at most q₀ < 1 for every volume;
   - the ascent: at every turn and every volume, q̃(N+1)^L ≤ q̃(N), where L is their odd block.

  Argument (arithmetic of the ascent).
  Let d = log(1/q₀)/a(0). Induction on N: q̃(N, p) ≤ 1/exp(d · a(N)).
  - N = 0: 1/exp(d · a(0)) = q₀, and the wall gives q̃(0, p) ≤ q₀.
  - Step: a(N) = L · a(N+1) (their schedule: the denominator is multiplied by the block).
    q̃(N+1)^L ≤ q̃(N) ≤ 1/exp(d · a(N)) = (1/exp(d · a(N+1)))^L, and the L-th root is
    increasing (L ≥ 1), hence q̃(N+1) ≤ 1/exp(d · a(N+1)).
  Then `stepGuardNorm_iff`.
-/
import Etape14

noncomputable section
namespace Bastos.ARC.Etape15
open YangMills MeasureTheory Bastos.ARC.V4

/-- The block of the schedule gives the exact ratio of two successive spacings. -/
theorem spacing_eq_block_mul_next_spacing (S : YM.Schedule) (N : ℕ) :
    S.a N = ((S.block N).val : ℝ) * S.a (N + 1) := by
  have hL : (0 : ℝ) < (S.block N).val := by exact_mod_cast (S.block N).property
  rw [S.a_step, mul_comm, div_mul_cancel₀ _ hL.ne']

/-- The beam, reduced to the wall and the ascent of level. -/
theorem beam_by_ascent {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (q0 : ℝ) (hq0 : 0 < q0) (hq01 : q0 < 1)
    (paroi : ∀ p, contractionNorm (Bastos.ARC.Etape13.builtVacuum C hb) 0 p ≤ ENNReal.ofReal q0)
    (montee : ∀ N p,
      contractionNorm (Bastos.ARC.Etape13.builtVacuum C hb) (N + 1) p ^ (C.S.block N).val
        ≤ contractionNorm (Bastos.ARC.Etape13.builtVacuum C hb) N p) :
    StepGuardNorm (Bastos.ARC.Etape13.builtVacuum C hb) (Real.log (1 / q0) / C.S.a 0) := by
  let d := Real.log (1 / q0) / C.S.a 0
  let b (N : ℕ) := 1 / Real.exp (d * C.S.a N)
  have hb0 : b 0 = q0 := by
    have hratio : 1 < 1 / q0 := (lt_div_iff₀ hq0).mpr (by simpa using hq01)
    dsimp only [b, d]
    rw [div_mul_cancel₀ _ (C.S.a_pos 0).ne', Real.exp_log (zero_lt_one.trans hratio)]
    simp
  have hstep (N : ℕ) : b N = b (N + 1) ^ (C.S.block N).val := by
    have hscale : d * C.S.a N = (C.S.block N).val * (d * C.S.a (N + 1)) := by
      calc
        d * C.S.a N = d * ((C.S.block N).val * C.S.a (N + 1)) :=
          congrArg (d * ·) (spacing_eq_block_mul_next_spacing C.S N)
        _ = _ := by ring
    simp only [b, hscale, Real.exp_nat_mul, one_div, inv_pow]
  apply (stepGuardNorm_iff _ _).mpr
  intro N p
  change _ ≤ ENNReal.ofReal (b N)
  induction N with
  | zero => simpa only [hb0] using paroi p
  | succ N ih =>
    have hL : (0 : ℝ) < (C.S.block N).val := by exact_mod_cast (C.S.block N).property
    apply (ENNReal.strictMono_rpow_of_pos hL).le_iff_le.mp
    simp only [ENNReal.rpow_natCast]
    calc
      _ ≤ _ := montee N p
      _ ≤ ENNReal.ofReal (b N) := ih
      _ = _ := by
        rw [hstep N, ENNReal.ofReal_pow (show 0 ≤ b (N + 1) by dsimp [b]; positivity)]

-- French names kept as aliases (cited in the memoir and earlier documents).
alias maille_eq_bloc_mul_maille_suivante := spacing_eq_block_mul_next_spacing
alias poutre_par_la_montee := beam_by_ascent

end Bastos.ARC.Etape15

#print axioms Bastos.ARC.Etape15.beam_by_ascent
