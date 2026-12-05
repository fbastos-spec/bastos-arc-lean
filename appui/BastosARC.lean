/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/

/-!
# Bastos.ARC: the signature

Every theorem of this edition lives under the namespace `Bastos.ARC`.
To display the signature in Lean: `#eval Bastos.ARC.signature`.
-/

namespace Bastos.ARC

/-- The author. -/
def author : String := "Filipe Bastos"

/-- The work. -/
def work : String := "ARC, Architecture of Relational Coherence"

/-- The website of the corpus. -/
def site : String := "https://bastosfilipe.com"

/-- The license. -/
def license : String := "CC BY 4.0"

/-- The full signature. -/
def signature : String := author ++ " · " ++ work ++ " · " ++ site ++ " · ORCID 0009-0003-6671-1323 · " ++ license

-- French names kept as aliases (cited in the memoir and earlier documents).
def auteur : String := author
def oeuvre : String := work
def licence : String := license

end Bastos.ARC

#eval Bastos.ARC.signature
