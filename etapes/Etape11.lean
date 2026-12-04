/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 11 du plan : le transfert a un vecteur propre dont la valeur propre atteint sa norme.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Argument, avec les lemmes de l'inventaire de Sol.
  1. Tr est autoadjoint (étape 7) : son rayon spectral vaut sa norme
     (`ContinuousLinearMap.spectralRadius_eq_nnnorm`).
  2. Un point λ du spectre atteint le rayon spectral en module
     (`spectrum.exists_nnnorm_eq_spectralRadius`), donc ‖λ‖ = ‖Tr‖.
  3. Tr ≠ 0, donc λ ≠ 0. Tr est compact (étape 10b) : un point non nul du spectre est une
     valeur propre (`IsCompactOperator.hasEigenvalue_iff_mem_spectrum`).
  4. Une valeur propre donne un vecteur propre non nul
     (`Module.End.HasEigenvalue.exists_hasEigenvector`), que l'on normalise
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

/-- Le transfert a un vecteur propre unitaire dont la valeur propre a pour module sa norme. -/
theorem vecteur_propre_extremal {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p) (hne : Bastos.ARC.Etape7.Tr C N p hb ≠ 0) :
    ∃ (lam : ℂ) (u : Etat C N p), ‖u‖ = 1 ∧ ‖lam‖ = ‖Bastos.ARC.Etape7.Tr C N p hb‖ ∧
      Bastos.ARC.Etape7.Tr C N p hb u = lam • u := by
  let T := Bastos.ARC.Etape7.Tr C N p hb
  letI : Nontrivial (Etat C N p →L[ℂ] Etat C N p) := ⟨⟨T, 0, hne⟩⟩
  obtain ⟨lam, hspec, hrad⟩ := spectrum.exists_nnnorm_eq_spectralRadius T
  rw [T.spectralRadius_eq_nnnorm (Bastos.ARC.Etape7.Tr_autoadjoint C N p hb)] at hrad
  have hnorm : ‖lam‖ = ‖T‖ := congrArg NNReal.toReal (ENNReal.coe_injective hrad)
  have hlam : lam ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ norm_pos_iff.mpr hne)
  have hcompact : IsCompactOperator T := Bastos.ARC.Etape10b.transfert_compact C N p hb
  obtain ⟨v, hv⟩ := ((hcompact.hasEigenvalue_iff_mem_spectrum hlam).mpr hspec).exists_hasEigenvector
  have heig : T v = lam • v := hv.apply_eq_smul
  refine ⟨lam, NormedSpace.normalize v, NormedSpace.norm_normalize hv.2, hnorm, ?_⟩
  change T (‖v‖⁻¹ • v) = lam • (‖v‖⁻¹ • v)
  rw [T.map_smul_of_tower, heig, smul_comm]

end Bastos.ARC.Etape11

#print axioms Bastos.ARC.Etape11.vecteur_propre_extremal
