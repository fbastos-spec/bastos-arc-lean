/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
import ARC_Direct
namespace YangMills.ARC.SansReseau
open YangMills.ARC.Direct

/-- The realisation of pure gauge theory is an explicit predicate of the requester.
    The public axioms, the realisation and the gap concern the same theory. -/
theorem resolution
    (Realise : GaugeGroup → (H : HilbertSpace) → (L : FieldLabels) → WightmanTheory H L → Prop)
    (data : ∀ g : GaugeGroup, g.IsSimple → ∃ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L),
      Realise g H L T ∧ T.Axioms ∧ ∃ Δ : ℝ, 0 < Δ ∧ Control T Δ) :
    ∀ g : GaugeGroup, g.IsSimple → ∃ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L),
      Realise g H L T ∧ T.Axioms ∧ Gap T := by
  intro g hg
  obtain ⟨H,L,T,hr,ha,d,hp,hc⟩ := data g hg
  exact ⟨H,L,T,hr,ha,gap_of_control T ha.w0 hp hc⟩

#print axioms resolution
end YangMills.ARC.SansReseau
