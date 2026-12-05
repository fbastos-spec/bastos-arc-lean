/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 10b of the plan: the transfer is compact.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.
  Assembles steps 7, 8, 9 and 10a, all accepted.

  Argument.
  1. `output C N p f x = ∫ y, heat a β x y * f y ∂μ` (Transfert.lean, `transfer`), with a
     continuous kernel on Leaf × Leaf (`heat_cont`), and Leaf compact.
  2. For ε = 1/(k+1), step 10a gives a sum K_k = Σ_j u_j(x) v_j(y), within ε of heat
     uniformly.
  3. The operator T_k with kernel K_k sends f to Σ_j (∫ v_j f dμ) · u_j: its image fits in
     the span of the u_j (seen in L²). It is therefore compact (step 9).
  4. ‖Tr − T_k‖ ≤ ε, by step 8 applied to the kernel heat − K_k.
  5. T_k → Tr in norm; a limit of compact operators is compact
     (`isCompactOperator_of_tendsto`).
-/
import Etape7
import Etape8
import Etape9
import Etape10a

noncomputable section
namespace Bastos.ARC.Etape10b
open YangMills MeasureTheory Bastos.ARC.V4

open YM.Slice Filter
open scoped Topology ENNReal ComplexConjugate

/-- A continuous row of the kernel times an L² state is an integrable function. -/
private theorem row_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (v : C(X, ℂ)) (f : Lp ℂ 2 μ) : Integrable (fun y => v y * f y) μ :=
  ((Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).bdd_mul
    v.continuous.aestronglyMeasurable (Eventually.of_forall v.norm_coe_le_norm)

/-- At fixed precision, the sum of products gives a compact operator
    whose distance to the transfer is controlled in operator norm. -/
private theorem approximation {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : States C N p →L[ℂ] States C N p, IsCompactOperator A ∧
      ‖Bastos.ARC.Etape7.Tr C N p hb - A‖ ≤ ε := by
  classical
  let X := Leaf g.core YM.timeAxis (C.side N p)
  let μ := mu C N p
  let K : C(X × X, ℂ) := ⟨fun z => heat YM.timeAxis (C.beta N p) z.1 z.2, heat_cont _ _⟩
  obtain ⟨m, u, v, huv⟩ := Bastos.ARC.Etape10a.approx_by_products K ε hε
  let J : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let c (j : Fin m) := innerSL ℂ (J (star (v j)))
  have coef (j : Fin m) (f : Lp ℂ 2 μ) : c j f = ∫ y, v j y * f y ∂μ := by
    change inner ℂ (J (star (v j))) f = _
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℂ) (star (v j))] with y hy
    change J (star (v j)) y = star (v j y) at hy
    rw [RCLike.inner_apply', hy]
    simp
  let B : Lp ℂ 2 μ →L[ℂ] C(X, ℂ) := ∑ j, (c j).smulRight (u j)
  let A := J.comp B
  have expand (f : Lp ℂ 2 μ) : B f = ∑ j, (c j f) • u j := by
    simp [B, sum_apply]
  refine ⟨A, Bastos.ARC.Etape9.finite_rank_compact A m (fun j => J (u j)) ?_, ?_⟩
  · intro f
    change J (B f) ∈ _
    rw [expand, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let S (x y : X) := ∑ j, u j x * v j y
  have hS : Continuous (fun z : X × X => S z.1 z.2) := by
    unfold S
    fun_prop
  have action (f : Lp ℂ 2 μ) (x : X) :
      B f x = ∫ y, S x y * f y ∂μ := by
    rw [expand]
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, coef]
    simp only [S, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, mul_comm]
    · intro j _
      exact (row_integrable μ (v j) f).const_mul _
  apply ContinuousLinearMap.opNorm_le_bound _ hε.le
  intro f
  let D (x y : X) := K (x,y) - S x y
  have hD : StronglyMeasurable (Function.uncurry D) := (K.continuous.sub hS).stronglyMeasurable
  have rep : ⇑((Bastos.ARC.Etape7.Tr C N p hb - A) f) =ᵐ[μ] fun x => ∫ y, D x y * f y ∂μ := by
    filter_upwards [Lp.coeFn_sub (Bastos.ARC.Etape7.Tr C N p hb f) (A f),
      Bastos.ARC.Etape7.Tr_apply C N p hb f, ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℂ) (B f)]
      with x hsub hTr hA
    change ((Bastos.ARC.Etape7.Tr C N p hb f) - A f) x =
      Bastos.ARC.Etape7.Tr C N p hb f x - A f x at hsub
    change A f x = B f x at hA
    change ((Bastos.ARC.Etape7.Tr C N p hb f) - A f) x = _
    rw [hsub, hTr, hA, action]
    change (∫ y, K (x,y) * f y ∂μ) - (∫ y, S x y * f y ∂μ) = _
    have row : Continuous (fun y : X => (x,y)) := continuous_const.prodMk continuous_id
    have hKx : Integrable (fun y => K (x,y) * f y) μ :=
      row_integrable μ ⟨_, K.continuous.comp row⟩ f
    have hSx : Integrable (fun y => S x y * f y) μ :=
      row_integrable μ ⟨_, hS.comp row⟩ f
    rw [← integral_sub hKx hSx]
    apply integral_congr_ae
    filter_upwards with y
    exact (sub_mul _ _ _).symm
  have he := Bastos.ARC.Etape8.kernel_norm_le μ D hD ε hε.le huv f
  rw [Lp.norm_def, eLpNorm_congr_ae rep]
  have hfinite : ENNReal.ofReal ε * ‖f‖ₑ ≠ ⊤ := by finiteness
  simpa [ENNReal.toReal_mul, hε.le] using ENNReal.toReal_mono hfinite he

/-- The transfer is a compact operator. -/
theorem transfer_compact {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    (hb : 0 ≤ C.beta N p) : IsCompactOperator (Bastos.ARC.Etape7.Tr C N p hb) := by
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  choose A compactA bound using fun k => approximation C N p hb (δ k) (hδ k)
  refine isCompactOperator_of_tendsto (l := atTop) (F := A) ?_ (Eventually.of_forall compactA)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun k => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro k
  rw [norm_sub_rev]
  exact bound k

-- French names kept as aliases (cited in the memoir and earlier documents).
alias ligne_integrable := row_integrable
alias transfert_compact := transfer_compact

end Bastos.ARC.Etape10b

#print axioms Bastos.ARC.Etape10b.transfer_compact
