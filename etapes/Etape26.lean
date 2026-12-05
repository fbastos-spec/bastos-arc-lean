/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 26 of the plan: their two mirrors, and the +1 that separates them.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Addresses in the author's library:
  - ETAT_Yang_Mills_2026-12-01, layer 3, the fold: t ↔ 9 − t, with no fixed slice;
    two planes, between 4 and 5 and between 8 and 1;
  - Yang_Mills_le_revirement_2026-12-02, §3: their origin through `ZMod.valMinAbs` places the 0
    on a site, in place of the empty centre 4.5;
  - the author's rule: the 0 and the + 1 (« it never adds, it returns »).

  Their code (Cut.lean, `reflect_here`, read by Sol): in centred coordinate r,
  - the site cut acts by r ↦ −r;
  - the link cut acts by r ↦ −1 − r.
  (a) `site_mirror_occupied`: r ↦ −r has two fixed points, 0 and 2k: the occupied centre.
  (b) `link_mirror_empty`: r ↦ −1 − r has no fixed point: this is the author's fold,
      with no fixed slice, the empty centre.
  (c) `the_plus_one`: −1 − r = (−r) − 1. The two mirrors differ by one unit. The +1
      decides whether the centre is empty or occupied. Their vacuum is set at the fixed point of the
      site mirror, the 0 (steps 17, 25); the link mirror, the author's, has none.

  Nothing is assumed. Sol corrects the proofs, never the statements.
-/
import Etape1
import Etape25

namespace Bastos.ARC.Etape26

/-- (a) The site mirror: two fixed points, 0 and the opposite point. -/
theorem site_mirror_occupied (k : ℕ) (hk : 0 < k) :
    -(0 : ZMod (4 * k)) = 0 ∧ ∃ c : ZMod (4 * k), c ≠ 0 ∧ -c = c :=
  ⟨neg_zero, Bastos.ARC.Etape25.their_site_two_centres k hk⟩

/-- (b) The link mirror: no fixed point. The centre is empty. -/
theorem link_mirror_empty (l : ℕ) (hl : 2 ∣ l) (r : ZMod l) : -1 - r ≠ r := by
  intro h
  apply Bastos.ARC.Etape1.face_centre_empty l hl r (-1)
  linear_combination -h

/-- (b) on their period 4k. -/
theorem link_mirror_empty_period (k : ℕ) (r : ZMod (4 * k)) : -1 - r ≠ r :=
  link_mirror_empty (4 * k) ⟨2 * k, by ring⟩ r

/-- (c) The +1 separates the two mirrors. -/
theorem the_plus_one {R : Type*} [Ring R] (r : R) : -1 - r = (-r) - 1 := by abel

open YM.Lattice YM.Cells

/-- A site is fixed by the site cut exactly when its centred coordinate is fixed. -/
theorem site_junction {n : Side} (C : Cut n) (h : C.kind = .site) (x : Site n) :
    C.reflect x = x ↔ -(x C.pos - C.baseLine) = x C.pos - C.baseLine := by
  have formule : C.reflect x C.pos - C.baseLine = -(x C.pos - C.baseLine) := by
    rw [C.reflect_here, h]
    simp only [Kind.shift, Nat.cast_zero, sub_zero]
    ring
  constructor
  · intro hx
    rw [← formule, hx]
  · intro hr
    funext a
    by_cases ha : a = C.pos
    · subst a
      exact sub_left_inj.mp (formule.trans hr)
    · exact C.reflect_there x ha

/-- The link cut moves every site, whatever the base line. -/
theorem link_junction {n : Side} (C : Cut n) (h : C.kind = .link) (x : Site n) :
    C.reflect x ≠ x := by
  have formule : C.reflect x C.pos - C.baseLine = -1 - (x C.pos - C.baseLine) := by
    rw [C.reflect_here, h]
    simp only [Kind.shift, Nat.cast_one]
    ring
  intro hx
  rw [hx] at formule
  exact link_mirror_empty n.val ⟨C.half.val, C.even⟩ _ formule.symm

-- French names kept as aliases (cited in the memoir and earlier documents).
alias miroir_site_occupe := site_mirror_occupied
alias miroir_lien_vide := link_mirror_empty
alias miroir_lien_vide_periode := link_mirror_empty_period
alias le_plus_un := the_plus_one
alias raccord_site := site_junction
alias raccord_lien := link_junction

end Bastos.ARC.Etape26

#print axioms Bastos.ARC.Etape26.site_mirror_occupied
#print axioms Bastos.ARC.Etape26.link_mirror_empty
#print axioms Bastos.ARC.Etape26.link_mirror_empty_period
#print axioms Bastos.ARC.Etape26.the_plus_one
#print axioms Bastos.ARC.Etape26.site_junction
#print axioms Bastos.ARC.Etape26.link_junction
