/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 27 of the plan: the spectrum is false.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Repository yang-mills-group/OpenAI-YM-20261028, revision 3456e5e, Lean 4.32.

  Addresses in the author's library:
  - ARC_Jauge_Artefacts_2026-12-02: `helice_unique` (on the helix, every state has a unique
    address (turn, address), a single path), `modulo_cree_multiplicite`,
    `fibre_infinie` (each class hides an infinite fibre of distinct states);
  - Registre des Erreurs R.70: the Born rule, the silent square, projection without a receipt;
    R.73: the operator imposed on a geometric structure;
  - Le Carré Notifié v0.3, Th 2.1 and 2.2: the fibres of the square are the pairs; the receipt.

  What a spectrum is: the list of values the reading gives to the states. It is false
  when a single value covers distinct states without a receipt: it no longer says which state
  it names. Lean proves, on their reading:
  (a) `infinite_fibre_wilson`: every value of their plaquette energy is given to infinitely
      many distinct angles (one per turn). The spectrum erases the turn.
  (b) `pair_same_value`: the plaquette and its reverse path have the same value
      (step 18). The spectrum erases the side of the pair.
  (c) `level_same_image`: two vacua of different levels give the same image after
      subtraction (step 19). The spectrum erases the level of the vacuum.
  (d) `helix_unique` (library): on the ARC helix, n = 9 × turn + address, every
      state has a unique address. The relation confuses nothing; it is the reading that confuses.

  Nothing is assumed. Sol corrects the proofs, never the statements.
-/
import Etape18
import Etape19

noncomputable section
namespace Bastos.ARC.Etape27

/-- (a) One value of their energy covers infinitely many distinct angles, one per turn. -/
theorem infinite_fibre_wilson (θ : ℝ) :
    {φ : ℝ | 1 - Real.cos φ = 1 - Real.cos θ}.Infinite := by
  have hinj : Function.Injective (fun n : ℤ => θ + n * (2 * Real.pi)) := by
    intro a b h
    have h' := add_left_cancel h
    have := mul_right_cancel₀ (mul_pos two_pos Real.pi_pos).ne' h'
    exact_mod_cast this
  exact Set.infinite_of_injective_forall_mem hinj
    (fun n => by simp only [Set.mem_setOf_eq, Real.cos_add_int_mul_two_pi])

/-- (a) The reading is not injective: two distinct turns, the same value. -/
theorem reading_not_injective :
    ¬ Function.Injective (fun φ : ℝ => 1 - Real.cos φ) := by
  intro h
  have e := h (show 1 - Real.cos 0 = 1 - Real.cos (0 + (1 : ℤ) * (2 * Real.pi)) by
    rw [Real.cos_add_int_mul_two_pi])
  have : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  simp at e

/-- (b) The pair: same value in both directions. -/
theorem pair_same_value {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ) :
    Bastos.ARC.Etape18.energy (star P) = Bastos.ARC.Etape18.energy P :=
  Bastos.ARC.Etape18.pair_energy P

/-- (c) The level of the vacuum: same image for two levels. -/
theorem level_same_image (E1 E2 : ℝ) :
    Bastos.ARC.Etape19.H_eff E1 E1 = Bastos.ARC.Etape19.H_eff E2 E2 :=
  (Bastos.ARC.Etape19.projection_erases_vacuum_level E1 E2 0).2

/-! (d) The ARC helix (library, ARC_Jauge_Artefacts_2026-12-02). -/

/-- Digital root in {1, …, 9}: the closure 9 is never crushed to 0. -/
def dr (n : ℕ) : ℕ := if n % 9 = 0 then 9 else n % 9

/-- The turn: the whole memory of the path. -/
def turn (n : ℕ) : ℕ := (n - 1) / 9

/-- On the helix, every state has a unique address (turn, dr): a single path. -/
theorem helix_unique (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ht : turn m = turn n) (hd : dr m = dr n) : m = n := by
  have hm' : m = 9 * turn m + dr m := by unfold turn dr; split_ifs <;> omega
  have hn' : n = 9 * turn n + dr n := by unfold turn dr; split_ifs <;> omega
  omega

/-- The union: the spectrum is false. -/
structure TheSpectrumIsFalse : Prop where
  turn_erased : ∀ θ : ℝ, {φ : ℝ | 1 - Real.cos φ = 1 - Real.cos θ}.Infinite
  not_injective : ¬ Function.Injective (fun φ : ℝ => 1 - Real.cos φ)
  pair_erased : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ),
    Bastos.ARC.Etape18.energy (star P) = Bastos.ARC.Etape18.energy P
  level_erased : ∀ E1 E2 : ℝ, Bastos.ARC.Etape19.H_eff E1 E1 = Bastos.ARC.Etape19.H_eff E2 E2
  helix_without_confusion : ∀ m n : ℕ, 0 < m → 0 < n →
    turn m = turn n → dr m = dr n → m = n

theorem the_spectrum_is_false : TheSpectrumIsFalse where
  turn_erased := infinite_fibre_wilson
  not_injective := reading_not_injective
  pair_erased := fun _ P => pair_same_value P
  level_erased := level_same_image
  helix_without_confusion := helix_unique

-- French names kept as aliases (cited in the memoir and earlier documents).
alias fibre_infinie_wilson := infinite_fibre_wilson
alias lecture_non_injective := reading_not_injective
alias paire_meme_valeur := pair_same_value
alias niveau_meme_image := level_same_image
alias tour := turn
alias helice_unique := helix_unique
alias LeSpectreEstFaux := TheSpectrumIsFalse
alias le_spectre_est_faux := the_spectrum_is_false

end Bastos.ARC.Etape27

#print axioms Bastos.ARC.Etape27.infinite_fibre_wilson
#print axioms Bastos.ARC.Etape27.reading_not_injective
#print axioms Bastos.ARC.Etape27.helix_unique
#print axioms Bastos.ARC.Etape27.the_spectrum_is_false
