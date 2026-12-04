/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
import LecturesNorm
noncomputable section
namespace Bastos.ARC.V4
open YangMills YangMills.ARC.Direct

theorem gap_reunion_norm {g : GaugeGroup} {C : YM.Family g.core}
    {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (h0 : T.W0)
    (V : ∀ N p, VideTransfert C N p) {d : ℝ} (hd : 0 < d)
    (pas : PasGardeNorm V d) (ident : LecturesNorm C V T d) : Gap T :=
  gap_du_controle T h0 hd (controle_du_pas_norm T h0 pas ident)

theorem gap_de_la_hierarchie_norm {g : GaugeGroup} {C : YM.Family g.core}
    (T : Hierarchy (wilsonFamily C)) {o : ℕ → ℕ} (ht : T.Properties o)
    (V : ∀ N p, VideTransfert C N p) {d : ℝ} (hd : 0 < d)
    (pas : PasGardeNorm V d) (ident : LecturesNorm C V T.theory d) : Gap T.theory :=
  gap_reunion_norm T.theory ht.reconstruction.axioms.w0 V hd pas ident

theorem resolution_norm
    (Realise : GaugeGroup → (H : HilbertSpace) → (L : FieldLabels) → WightmanTheory H L → Prop)
    (donnees : ∀ g : GaugeGroup, g.IsSimple →
      ∃ (C : YM.Family g.core) (V : ∀ N p, VideTransfert C N p)
        (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L) (d : ℝ),
        Realise g H L T ∧ T.Axioms ∧ 0 < d ∧ PasGardeNorm V d ∧ LecturesNorm C V T d) :
    ∀ g : GaugeGroup, g.IsSimple → ∃ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L),
      Realise g H L T ∧ T.Axioms ∧ Gap T := by
  apply YangMills.ARC.SansReseau.resolution Realise
  intro g hg
  obtain ⟨C,V,H,L,T,d,hr,ha,hd,hp,hi⟩ := donnees g hg
  exact ⟨H,L,T,hr,ha,d,hd,controle_du_pas_norm T ha.w0 hp hi⟩

#print axioms gap_reunion_norm
#print axioms gap_de_la_hierarchie_norm
#print axioms resolution_norm
end Bastos.ARC.V4
