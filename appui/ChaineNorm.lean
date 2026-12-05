/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
import LecturesNorm
noncomputable section
namespace Bastos.ARC.V4
open YangMills YangMills.ARC.Direct

theorem gap_union_norm {g : GaugeGroup} {C : YM.Family g.core}
    {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (h0 : T.W0)
    (V : ∀ N p, TransferVacuum C N p) {d : ℝ} (hd : 0 < d)
    (pas : StepGuardNorm V d) (ident : ReadingsNorm C V T d) : Gap T :=
  gap_of_control T h0 hd (step_control_norm T h0 pas ident)

theorem gap_of_hierarchy_norm {g : GaugeGroup} {C : YM.Family g.core}
    (T : Hierarchy (wilsonFamily C)) {o : ℕ → ℕ} (ht : T.Properties o)
    (V : ∀ N p, TransferVacuum C N p) {d : ℝ} (hd : 0 < d)
    (pas : StepGuardNorm V d) (ident : ReadingsNorm C V T.theory d) : Gap T.theory :=
  gap_union_norm T.theory ht.reconstruction.axioms.w0 V hd pas ident

theorem resolution_norm
    (Realise : GaugeGroup → (H : HilbertSpace) → (L : FieldLabels) → WightmanTheory H L → Prop)
    (donnees : ∀ g : GaugeGroup, g.IsSimple →
      ∃ (C : YM.Family g.core) (V : ∀ N p, TransferVacuum C N p)
        (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L) (d : ℝ),
        Realise g H L T ∧ T.Axioms ∧ 0 < d ∧ StepGuardNorm V d ∧ ReadingsNorm C V T d) :
    ∀ g : GaugeGroup, g.IsSimple → ∃ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L),
      Realise g H L T ∧ T.Axioms ∧ Gap T := by
  apply YangMills.ARC.SansReseau.resolution Realise
  intro g hg
  obtain ⟨C,V,H,L,T,d,hr,ha,hd,hp,hi⟩ := donnees g hg
  exact ⟨H,L,T,hr,ha,d,hd,step_control_norm T ha.w0 hp hi⟩

#print axioms gap_union_norm
#print axioms gap_of_hierarchy_norm
#print axioms resolution_norm
-- French names kept as aliases (cited in the memoir and earlier documents).
alias gap_reunion_norm := gap_union_norm
alias gap_de_la_hierarchie_norm := gap_of_hierarchy_norm

end Bastos.ARC.V4
