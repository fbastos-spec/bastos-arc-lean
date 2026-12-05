/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 11 of the plan: the transfer has an eigenvector whose eigenvalue reaches its norm.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Argument, with the lemmas of Sol's inventory.
  1. Tr is self-adjoint (step 7): its spectral radius equals its norm
     (`ContinuousLinearMap.spectralRadius_eq_nnnorm`).
  2. A point λ of the spectrum reaches the spectral radius in modulus
     (`spectrum.exists_nnnorm_eq_spectralRadius`), hence ‖λ‖ = ‖Tr‖.
  3. Tr ≠ 0, hence λ ≠ 0. Tr is compact (step 10b): a nonzero point of the spectrum is an
     eigenvalue (`IsCompactOperator.hasEigenvalue_iff_mem_spectrum`).
  4. An eigenvalue gives a nonzero eigenvector
     (`Module.End.HasEigenvalue.exists_hasEigenvector`), which is normalised
     (`NormedSpace.norm_normalize`).
-/
import Etape7
import Etape10b
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section
namespace Bastos.ARC.Etape11
open YangMills MeasureTheory Bastos.ARC.V4

/-- The transfer has a unit eigenvector whose eigenvalue has modulus equal to its norm. -/
theorem extremal_eigenvector {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p) (hne : Bastos.ARC.Etape7.Tr C N p hb ≠ 0) :
    ∃ (lam : ℂ) (u : States C N p), ‖u‖ = 1 ∧ ‖lam‖ = ‖Bastos.ARC.Etape7.Tr C N p hb‖ ∧
      Bastos.ARC.Etape7.Tr C N p hb u = lam • u := by
  let T := Bastos.ARC.Etape7.Tr C N p hb
  letI : Nontrivial (States C N p →L[ℂ] States C N p) := ⟨⟨T, 0, hne⟩⟩
  obtain ⟨lam, hspec, hrad⟩ := spectrum.exists_nnnorm_eq_spectralRadius T
  rw [T.spectralRadius_eq_nnnorm (Bastos.ARC.Etape7.Tr_selfAdjoint C N p hb)] at hrad
  have hnorm : ‖lam‖ = ‖T‖ := congrArg NNReal.toReal (ENNReal.coe_injective hrad)
  have hlam : lam ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ norm_pos_iff.mpr hne)
  have hcompact : IsCompactOperator T := Bastos.ARC.Etape10b.transfer_compact C N p hb
  obtain ⟨v, hv⟩ := ((hcompact.hasEigenvalue_iff_mem_spectrum hlam).mpr hspec).exists_hasEigenvector
  have heig : T v = lam • v := hv.apply_eq_smul
  refine ⟨lam, NormedSpace.normalize v, NormedSpace.norm_normalize hv.2, hnorm, ?_⟩
  change T (‖v‖⁻¹ • v) = lam • (‖v‖⁻¹ • v)
  rw [T.map_smul_of_tower, heig, smul_comm]

-- French names kept as aliases (cited in the memoir and earlier documents).
alias vecteur_propre_extremal := extremal_eigenvector

end Bastos.ARC.Etape11

#print axioms Bastos.ARC.Etape11.extremal_eigenvector
