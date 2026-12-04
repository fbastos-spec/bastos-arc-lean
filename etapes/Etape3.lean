/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 3 du plan : le miroir sans siège, les tours impairs, l'espace pair.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.
  Chaque pièce reprend un de leurs théorèmes ou un champ de leur structure, sous son nom ARC.
-/
import YM.Cells.Cut
import YM.Lattice.Scale

namespace Bastos.ARC.Etape3
open YM YM.Cells YM.Lattice

/-- Pièce 4. Leur miroir `link` (Cut.lean, l. 86) : aucun site ne reste de son côté
    après réflexion. Le centre du miroir n'est la place de personne. -/
theorem miroir_sans_siege {n : Side} (C : Cut n) (h : C.kind = .link) {x}
    (hx : x ∈ C.sector) : C.reflect x ∉ C.sector :=
  C.link_switch h hx

/-- Pièce 5. Leur pas d'échelle (Scale.lean, l. 30–31) : chaque bloc est impair,
    et au moins 3. -/
theorem pas_impair (S : Schedule) (m : ℕ) :
    Odd (S.block m).val ∧ 3 ≤ (S.block m).val :=
  ⟨S.block_odd m, S.block_large m⟩

/-- Pièce 5 bis. Le dénominateur, produit des blocs, reste impair à tout tour
    (Scale.lean, l. 55). -/
theorem tours_impairs (S : Schedule) (m : ℕ) : Odd (S.denominator m).val :=
  S.den_odd m

/-- Pièce 6. Leur espace (Scale.lean, l. 33) : la période est multiple de 4, donc paire.
    L'espace est écrit avec des sièges, l'échelle sans. -/
theorem espace_pair (S : Schedule) (p : ℕ) : 4 ∣ (S.period p).val :=
  S.period_four p

end Bastos.ARC.Etape3

#print axioms Bastos.ARC.Etape3.miroir_sans_siege
#print axioms Bastos.ARC.Etape3.pas_impair
#print axioms Bastos.ARC.Etape3.tours_impairs
#print axioms Bastos.ARC.Etape3.espace_pair
