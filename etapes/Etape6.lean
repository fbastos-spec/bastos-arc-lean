/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 6 of the plan: the transfer enlarges no state.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.
  Relies on Sol's modules v4 (Pas, PasCentre) and v5 (PasNorm).

  Argument (to be transcribed into a proof, without changing the statement).
  1. The kernel `heat a β x y` is real and between 0 and 1 when β ≥ 0
     (PasCentre.lean: `weight_le_one`, and the bounds of `noyau_centre`).
  2. The measure `mu C N p` is a probability measure.
  3. Hence, for every x: ‖T f (x)‖ ≤ ∫ ‖f‖ dμ ≤ ‖f‖₂ (Cauchy-Schwarz on a probability
     measure, as in `norme_action_centree`, without the centring).
  4. A function bounded at every point by ‖f‖₂, on a probability measure, has L² norm
     at most ‖f‖₂.
  Same route as `contraction_demie`, with the kernel K instead of K − 1/2.
-/
import PasNorm

namespace Bastos.ARC.Etape6
open YangMills MeasureTheory Bastos.ARC.V4 YM YM.Slice Filter
open scoped ENNReal

private theorem weight_le_one {G : Gauge} {n : Lattice.Side} {a : YM.Axis}
    {β : ℝ} (hb : 0 ≤ β) (x y : Leaf G a n) (u : Thread G a n) : weight a β x y u ≤ 1 := by
  have pot (v : Leaf G a n) : 0 ≤ potential a v :=
    Finset.sum_nonneg fun i _ => (G.price_range _).1
  have tr : 0 ≤ transition a x y u := Finset.sum_nonneg fun i _ => (G.price_range _).1
  have ep (v : Leaf G a n) : evenPart a β v ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (pot v)) (by norm_num))
  have et : Real.exp (-β * transition a x y u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) tr)
  unfold weight
  exact mul_le_one₀ (mul_le_one₀ (ep x) (Real.exp_pos _).le et) (Real.exp_pos _).le (ep y)

private theorem kernel_norm_le_one {G : Gauge} {n : Lattice.Side} {a : YM.Axis}
    {β : ℝ} (hb : 0 ≤ β) (x y : Leaf G a n) : ‖heat a β x y‖ ≤ 1 := by
  let b := ∫ u, weight a β x y u ∂(threads n G a)
  have hlo : 0 ≤ b := integral_nonneg fun u => (weight_pos a β x y u).le
  have hhi : b ≤ 1 := by
    have h := integral_mono_of_nonneg (μ := threads n G a)
      (Eventually.of_forall fun u => (weight_pos a β x y u).le) (integrable_const (1:ℝ))
      (Eventually.of_forall (weight_le_one hb x y))
    simpa [b] using h
  have he : heat a β x y = (b : ℂ) := integral_complex_ofReal
  simpa only [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlo] using hhi

/-- The raw transfer enlarges no state: its norm is at most 1. -/
theorem transfer_contracts {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p) (f : States C N p) :
    eLpNorm (output C N p f) 2 (mu C N p) ≤ ‖f‖ₑ := by
  let K := heat YM.timeAxis (G := g.core) (n := C.side N p) (C.beta N p)
  have point (x : Leaf g.core YM.timeAxis (C.side N p)) : ‖output C N p f x‖ₑ ≤ ‖f‖ₑ := by
    change ‖∫ y, K x y * f y ∂(mu C N p)‖ₑ ≤ ‖f‖ₑ
    calc
      _ ≤ ∫⁻ y, ‖K x y * f y‖ₑ ∂(mu C N p) := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, ‖f y‖ₑ ∂(mu C N p) := by
        apply lintegral_mono
        intro y
        change ‖K x y * f y‖ₑ ≤ ‖f y‖ₑ
        rw [← ofReal_norm, ← ofReal_norm (f y), norm_mul]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_left (norm_nonneg _) (kernel_norm_le_one hb x y))
      _ = eLpNorm (⇑f) 1 (mu C N p) := (eLpNorm_one_eq_lintegral_enorm).symm
      _ ≤ ‖f‖ₑ := by
        rw [Lp.enorm_def]
        exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f)
  simpa using (eLpNorm_le_of_ae_enorm_bound (μ := mu C N p) (p := 2) (Eventually.of_forall point))

-- French names kept as aliases (cited in the memoir and earlier documents).
alias poids_au_plus_un := weight_le_one
alias norme_noyau_le_un := kernel_norm_le_one
alias transfert_contracte := transfer_contracts

end Bastos.ARC.Etape6

#print axioms Bastos.ARC.Etape6.transfer_contracts
