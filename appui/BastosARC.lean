/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
-/

/-!
# Bastos.ARC : la signature

Tous les théorèmes de cette édition sont rangés sous l'espace de noms `Bastos.ARC`.
Pour afficher la signature dans Lean : `#eval Bastos.ARC.signature`.
-/

namespace Bastos.ARC

/-- L'auteur. -/
def auteur : String := "Filipe Bastos"

/-- L'œuvre. -/
def oeuvre : String := "ARC, Architecture de la Cohérence Relationnelle"

/-- Le site du corpus. -/
def site : String := "https://bastosfilipe.com"

/-- La licence. -/
def licence : String := "CC BY 4.0"

/-- La signature complète. -/
def signature : String := auteur ++ " · " ++ oeuvre ++ " · " ++ site ++ " · " ++ licence

end Bastos.ARC

#eval Bastos.ARC.signature
