/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
Compiled with Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Step 0 of the ARC corpus: the Founding Figure, the fold k_arc = 1/2 and Tsirelson's
  ceiling 2√2 without Hilbert space.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.
  Compatible with Lean 4.32.0 (Mathlib 81a5d257) and Lean 4 Web (live.lean-lang.org).

  Pieces of the corpus:
  - Volume 2: La Figure (two concentric circles, tangent square, circumscribed diameter √2,
    distinction between the double 2x, which keeps the sign, and the square x², which erases it);
  - Emergence of Quantum Correlations via Sequential Geometric Projection (v4.1):
    linear reading tariff, singlet correlation -⟨a, b⟩ without Hilbert space,
    antipodal no-signalling and Tsirelson's ceiling 2√2 from the geometry of the square;
  - Direct bridge to Step 22 (Yang–Mills): the Wilson profile 1 - cos θ is the fold (1/2)
    of the square of the oriented chord 2·sin(θ/2).

  No hidden hypothesis: only Mathlib's standard Euclidean structures are used,
  with no complex Hilbert space and no postulated Born rule.
-/
import BastosARC
import Mathlib

noncomputable section
namespace Bastos.ARC.FigureFondamentale

/-! ### 1. The Founding Figure: two concentric circles, a tangent square and √2 -/

/-- Side of the square tangent to the inner circle of radius r. -/
def squareSide (r : ℝ) : ℝ := 2 * r

/-- Radius R of the outer circumscribed circle through the four vertices of the square. -/
def circumRadius (r : ℝ) : ℝ := r * Real.sqrt 2

/-- Area of a disc of radius r. -/
def diskArea (r : ℝ) : ℝ := Real.pi * r ^ 2

/-- Closed operator: the square of √2 gives back exactly 2. -/
theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

/-- From the centre to each vertex of the tangent square: r² + r² = R². -/
theorem pythagoras_vertices (r : ℝ) :
    r ^ 2 + r ^ 2 = circumRadius r ^ 2 := by
  unfold circumRadius
  rw [mul_pow, sqrt_two_sq]
  ring

/-- The diameter 2R of the circumscribed circle coincides with the diagonal c·√2 of the square. -/
theorem circumdiameter_eq_diagonal (r : ℝ) :
    2 * circumRadius r = squareSide r * Real.sqrt 2 := by
  unfold circumRadius squareSide
  ring

/-- Pythagoras on the whole square: c² + c² = (2R)². -/
theorem square_diagonal_pythagoras (r : ℝ) :
    squareSide r ^ 2 + squareSide r ^ 2 = (2 * circumRadius r) ^ 2 := by
  rw [circumdiameter_eq_diagonal, mul_pow, sqrt_two_sq]
  ring

/-- π does not come alone: the outer disc is 2πr², linked to the inner disc πr²
    by R = r√2, and the annulus between the two circles has the same area as the inscribed disc. -/
theorem two_pi_linked_and_annulus (r : ℝ) :
    diskArea (circumRadius r) = 2 * diskArea r ∧
    diskArea (circumRadius r) - diskArea r = diskArea r := by
  unfold diskArea circumRadius
  rw [mul_pow, sqrt_two_sq]
  constructor <;> ring

/-- Fold constant k_arc = 1/2: inscription ratio of the areas of the two discs. -/
theorem fold_constant_k_arc (r : ℝ) (hr : r ≠ 0) :
    diskArea r / diskArea (circumRadius r) = 1 / 2 := by
  rw [(two_pi_linked_and_annulus r).1]
  have ha : diskArea r ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hr)
  field_simp <;> ring

/-! ### 2. The double (2x), the square (x²) and the bridge to Wilson (Step 22) -/

/-- On nonzero reals, the double and the square coincide only at the single point x = 2. -/
theorem double_eq_square_iff_two (x : ℝ) (hx : x ≠ 0) :
    x ^ 2 = 2 * x ↔ x = 2 := by
  constructor
  · intro h
    have hfac : x * (x - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h0 | h2
    · exact absurd h0 hx
    · linarith
  · rintro rfl
    norm_num

/-- The double keeps the sign of orientation; the square erases it. -/
theorem double_keeps_sign_square_erases (x : ℝ) :
    2 * (-x) = -(2 * x) ∧ (-x) ^ 2 = x ^ 2 := by
  constructor <;> ring

/-- Dividing the area c² by the half-side c/2 (fold 1/2) gives back the linear double 2c. -/
theorem fold_restores_double (c : ℝ) (hc : c ≠ 0) :
    c ^ 2 / (c / 2) = 2 * c := by
  field_simp <;> ring

/-- Oriented chord on the unit circle: keeps the sign of the half-angle (the bit of the turn). -/
def orientedChord (θ : ℝ) : ℝ := 2 * Real.sin (θ / 2)

/-- A full turn of 2π flips the sign of the oriented chord. -/
theorem chord_flips_at_turn (θ : ℝ) :
    orientedChord (θ + 2 * Real.pi) = - orientedChord θ := by
  unfold orientedChord
  rw [show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring, Real.sin_add_pi]
  ring

/-- Direct bridge to Step 22: the angular Wilson profile 1 - cos θ is the fold (1/2)
    of the square of the oriented chord, an operation that erases the sign of the turn. -/
theorem wilson_fold_of_chord (θ : ℝ) :
    1 - Real.cos θ = (1 / 2) * orientedChord θ ^ 2 := by
  have hw : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  rw [hw]
  unfold orientedChord
  ring

/-! ### 3. Separable Bell signature: reading confined to the edges of the square (|S| ≤ 2) -/

/-- CHSH combination for four factorised local answers a0, a1, b0, b1 ∈ [-1, 1]. -/
def chshLocal (a0 a1 b0 b1 : ℝ) : ℝ :=
  a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1

/-- Under the local separability hypothesis bounded by the unit side 1, |CHSH| ≤ 2. -/
theorem bell_separable_bound (a0 a1 b0 b1 : ℝ)
    (ha0 : |a0| ≤ 1) (ha1 : |a1| ≤ 1) (hb0 : |b0| ≤ 1) (hb1 : |b1| ≤ 1) :
    |chshLocal a0 a1 b0 b1| ≤ 2 := by
  obtain ⟨ha0l, ha0u⟩ := abs_le.mp ha0
  obtain ⟨ha1l, ha1u⟩ := abs_le.mp ha1
  obtain ⟨hb0l, hb0u⟩ := abs_le.mp hb0
  obtain ⟨hb1l, hb1u⟩ := abs_le.mp hb1
  unfold chshLocal
  apply abs_le.mpr
  constructor
  · by_cases hp : 0 ≤ b0 + b1 <;> by_cases hm : 0 ≤ b0 - b1 <;> nlinarith
  · by_cases hp : 0 ≤ b0 + b1 <;> by_cases hm : 0 ≤ b0 - b1 <;> nlinarith

/-! ### 4. Sequential ARC protocol: linear tariff, correlation -⟨a, b⟩ and no-signalling -/

section EspaceEuclidien
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sym_inner (x y : E) : inner ℝ x y = inner ℝ y x := by
  simpa using (inner_conj_symm (𝕜 := ℝ) y x)

private theorem inner_self_norm_sq (v : E) : inner ℝ v v = ‖v‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℝ) v

private theorem inner_add_r (x y z : E) :
    inner ℝ x (y + z) = inner ℝ x y + inner ℝ x z := by
  rw [sym_inner x (y + z), inner_add_left, sym_inner y x, sym_inner z x]

private theorem inner_neg_l (x y : E) : inner ℝ (-x) y = - inner ℝ x y := by
  rw [← neg_one_smul ℝ x, inner_smul_left]
  simp

private theorem inner_neg_r (x y : E) : inner ℝ x (-y) = - inner ℝ x y := by
  rw [sym_inner x (-y), inner_neg_l, sym_inner y x]

/-- Balance of the uniform linear tariff (density 1/2 on [-1, 1], coming from Archimedes'
    cylindrical projection on S²): [-1, u) of length u + 1 gives +1 and (u, 1] of
    length 1 - u gives -1, which gives back exactly the linear projection u. -/
theorem linear_tariff_bob (u : ℝ) :
    (1 / 2 : ℝ) * ((u - (-1)) * 1 + (1 - u) * (-1)) = u := by
  ring

/-- Sequential ARC correlation without Hilbert space: with the relational update
    λ' = (-A) • a keeping zero spin and A² = 1 (off the measure-zero equator),
    the conditional mean answer gives back exactly -⟨a, b⟩. -/
theorem sequential_correlation_arc (a b : E) (A : ℝ) (hA : A ^ 2 = 1) :
    A * inner ℝ b ((-A) • a) = - inner ℝ a b := by
  rw [inner_smul_right, sym_inner b a]
  linear_combination - (inner ℝ a b) * hA

/-- No-signalling: by the antipodal symmetry A(-λ) = -A(λ), Bob's marginal on
    each pair {λ, -λ} is identically zero whatever setting a Alice chooses. -/
theorem antipodal_no_signalling (a b : E) (A : ℝ) :
    inner ℝ b ((-A) • a) + inner ℝ b ((-(-A)) • a) = 0 := by
  rw [inner_smul_right, inner_smul_right]
  ring

/-! ### 5. Tsirelson's ceiling 2√2 without Hilbert space -/

/-- Geometric singlet correlation coming from the sequential ARC protocol. -/
def correlationARC (a b : E) : ℝ := - inner ℝ a b

/-- Geometric CHSH functional on any real Euclidean space. -/
def chshARC (a0 a1 b0 b1 : E) : ℝ :=
  correlationARC a0 b0 + correlationARC a0 b1 + correlationARC a1 b0 - correlationARC a1 b1

theorem expand_sum_sq (x y : E) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := by
  rw [← inner_self_norm_sq (x + y), ← inner_self_norm_sq x, ← inner_self_norm_sq y,
      inner_add_left, inner_add_r, inner_add_r, sym_inner y x]
  ring

theorem expand_diff_sq (x y : E) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
  rw [sub_eq_add_neg, expand_sum_sq, inner_neg_r, norm_neg]
  ring

/-- Parallelogram law: the sum of the squares of the diagonals is twice the sum
    of the squares of the sides. -/
theorem parallelogram_identity (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [expand_sum_sq, expand_diff_sq]
  ring

/-- For two unit axes b0 and b1, the sum of the squares of the diagonals is exactly 4. -/
theorem unit_diagonals_sum_four (b0 b1 : E) (hb0 : ‖b0‖ = 1) (hb1 : ‖b1‖ = 1) :
    ‖b0 + b1‖ ^ 2 + ‖b0 - b1‖ ^ 2 = 4 := by
  rw [parallelogram_identity, hb0, hb1]
  norm_num

/-- When b0 and b1 are the orthogonal sides of a unit square, each diagonal
    has square 2 (length √2 of the Founding Figure). -/
theorem orthogonal_square_diagonals (b0 b1 : E)
    (hb0 : ‖b0‖ = 1) (hb1 : ‖b1‖ = 1) (hperp : inner ℝ b0 b1 = 0) :
    ‖b0 + b1‖ ^ 2 = 2 ∧ ‖b0 - b1‖ ^ 2 = 2 := by
  rw [expand_sum_sq, expand_diff_sq, hb0, hb1, hperp]
  constructor <;> norm_num

theorem chshARC_factored (a0 a1 b0 b1 : E) :
    chshARC a0 a1 b0 b1 = - (inner ℝ a0 (b0 + b1) + inner ℝ a1 (b0 - b1)) := by
  unfold chshARC correlationARC
  rw [inner_add_r, sub_eq_add_neg b0 b1, inner_add_r, inner_neg_r]
  ring

/-- Tsirelson's theorem without Hilbert space: for four unit directions of a
    real Euclidean space, the sequential ARC correlation is capped at 2√2. -/
theorem tsirelson_without_hilbert (a0 a1 b0 b1 : E)
    (ha0 : ‖a0‖ = 1) (ha1 : ‖a1‖ = 1) (hb0 : ‖b0‖ = 1) (hb1 : ‖b1‖ = 1) :
    |chshARC a0 a1 b0 b1| ≤ 2 * Real.sqrt 2 := by
  have h0 : ‖inner ℝ a0 (b0 + b1)‖ ≤ ‖a0‖ * ‖b0 + b1‖ := norm_inner_le_norm a0 (b0 + b1)
  rw [Real.norm_eq_abs, ha0, one_mul] at h0
  have h1 : ‖inner ℝ a1 (b0 - b1)‖ ≤ ‖a1‖ * ‖b0 - b1‖ := norm_inner_le_norm a1 (b0 - b1)
  rw [Real.norm_eq_abs, ha1, one_mul] at h1
  obtain ⟨h0l, h0u⟩ := abs_le.mp h0
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  have hS : |chshARC a0 a1 b0 b1| ≤ ‖b0 + b1‖ + ‖b0 - b1‖ := by
    rw [chshARC_factored]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hB0 : 0 ≤ 2 * Real.sqrt 2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)
  have hB2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, sqrt_two_sq]; norm_num
  have huv2 : (‖b0 + b1‖ + ‖b0 - b1‖) ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (‖b0 + b1‖ - ‖b0 - b1‖),
               unit_diagonals_sum_four b0 b1 hb0 hb1]
  have hsum : ‖b0 + b1‖ + ‖b0 - b1‖ ≤ 2 * Real.sqrt 2 := by
    rcases le_or_gt (‖b0 + b1‖ + ‖b0 - b1‖) (2 * Real.sqrt 2) with hle | hgt
    · exact hle
    · exfalso
      nlinarith [hB0, hB2, huv2]
  exact hS.trans hsum

/-- Geometric saturation on the Founding Figure: as soon as e1 and e2 are two orthogonal
    unit sides of a square, orienting Alice along the two circumscribed diagonals
    reaches exactly 2√2 and strictly exceeds Bell's separable ceiling 2. -/
theorem tsirelson_attained_on_square (e1 e2 : E)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (hperp : inner ℝ e1 e2 = 0) :
    ∃ a0 a1 : E, ‖a0‖ = 1 ∧ ‖a1‖ = 1 ∧
      chshARC a0 a1 e1 e2 = 2 * Real.sqrt 2 ∧ 2 < chshARC a0 a1 e1 e2 := by
  let s := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := sqrt_two_sq
  have hs_ne : s ≠ 0 := by
    intro hz; rw [hz] at hs2; norm_num at hs2
  have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg 2) (Ne.symm hs_ne)
  have hdiag := orthogonal_square_diagonals e1 e2 he1 he2 hperp
  let a0 : E := - ((1 / s) • (e1 + e2))
  let a1 : E := - ((1 / s) • (e1 - e2))
  have ha0_sq : ‖a0‖ ^ 2 = 1 := by
    dsimp [a0]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hs_pos),
        mul_pow, hdiag.1, div_pow, hs2]
    norm_num
  have ha1_sq : ‖a1‖ ^ 2 = 1 := by
    dsimp [a1]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hs_pos),
        mul_pow, hdiag.2, div_pow, hs2]
    norm_num
  have ha0 : ‖a0‖ = 1 := by
    have hfac : (‖a0‖ - 1) * (‖a0‖ + 1) = 0 := by linear_combination ha0_sq
    rcases mul_eq_zero.mp hfac with h | h <;> linarith [norm_nonneg a0]
  have ha1 : ‖a1‖ = 1 := by
    have hfac : (‖a1‖ - 1) * (‖a1‖ + 1) = 0 := by linear_combination ha1_sq
    rcases mul_eq_zero.mp hfac with h | h <;> linarith [norm_nonneg a1]
  have hss : (1 / s) * 2 = s := by
    rw [← hs2]
    field_simp <;> ring
  have hval : chshARC a0 a1 e1 e2 = 2 * s := by
    rw [chshARC_factored]
    dsimp [a0, a1]
    rw [inner_neg_l, inner_neg_l, sym_inner ((1 / s) • (e1 + e2)) (e1 + e2),
        sym_inner ((1 / s) • (e1 - e2)) (e1 - e2), inner_smul_right, inner_smul_right,
        inner_self_norm_sq (e1 + e2), inner_self_norm_sq (e1 - e2), hdiag.1, hdiag.2, hss]
    ring
  have hgt1 : 1 < s := by
    by_contra hle
    have h1 : s ≤ 1 := le_of_not_gt hle
    have hprod : 0 ≤ (1 - s) * (1 + s) :=
      mul_nonneg (by linarith) (by linarith [Real.sqrt_nonneg 2])
    have hid : (1 - s) * (1 + s) = 1 - s ^ 2 := by ring
    linarith [hs2]
  exact ⟨a0, a1, ha0, ha1, hval, by linarith⟩

end EspaceEuclidien

/-! ### 6. Arithmetic synthesis of the ARC table, and union -/

/-- ARC structural decomposition: 4 configurations × fold (1/2) × (side 1 vs diameter √2),
    and exact geometric mean (2√2)² = 2 × 4 between Bell (2) and no-signalling (4). -/
theorem arc_ceiling_table :
    4 * (1 / 2 : ℝ) * 1 = 2 ∧
    4 * (1 / 2 : ℝ) * Real.sqrt 2 = 2 * Real.sqrt 2 ∧
    (2 * Real.sqrt 2) ^ 2 = 2 * 4 := by
  refine ⟨by norm_num, by ring, ?_⟩
  rw [mul_pow, sqrt_two_sq]
  norm_num

structure TheFoundingFigure : Prop where
  diameter_diagonal : ∀ r : ℝ, 2 * circumRadius r = squareSide r * Real.sqrt 2
  two_pi_and_annulus : ∀ r : ℝ,
    diskArea (circumRadius r) = 2 * diskArea r ∧
    diskArea (circumRadius r) - diskArea r = diskArea r
  fold_k_arc : ∀ r : ℝ, r ≠ 0 → diskArea r / diskArea (circumRadius r) = 1 / 2
  double_vs_square : ∀ x : ℝ, x ≠ 0 → (x ^ 2 = 2 * x ↔ x = 2)
  wilson_fold_chord : ∀ θ : ℝ, 1 - Real.cos θ = (1 / 2) * orientedChord θ ^ 2
  bell_separable : ∀ a0 a1 b0 b1 : ℝ,
    |a0| ≤ 1 → |a1| ≤ 1 → |b0| ≤ 1 → |b1| ≤ 1 → |chshLocal a0 a1 b0 b1| ≤ 2
  tsirelson_euclidean : ∀ (a0 a1 b0 b1 : PiLp 2 (fun _ : Fin 3 => ℝ)),
    ‖a0‖ = 1 → ‖a1‖ = 1 → ‖b0‖ = 1 → ‖b1‖ = 1 →
    |chshARC a0 a1 b0 b1| ≤ 2 * Real.sqrt 2

theorem the_founding_figure : TheFoundingFigure where
  diameter_diagonal := circumdiameter_eq_diagonal
  two_pi_and_annulus := two_pi_linked_and_annulus
  fold_k_arc := fold_constant_k_arc
  double_vs_square := double_eq_square_iff_two
  wilson_fold_chord := wilson_fold_of_chord
  bell_separable := bell_separable_bound
  tsirelson_euclidean := tsirelson_without_hilbert

-- French names kept as aliases (cited in the memoir and earlier documents).
alias coteCarre := squareSide
alias rayonCirconscrit := circumRadius
alias aireDisque := diskArea
alias racine_deux_carre := sqrt_two_sq
alias pythagore_sommets := pythagoras_vertices
alias diametre_circonscrit_eq_diagonale := circumdiameter_eq_diagonal
alias diagonale_carre_pythagore := square_diagonal_pythagoras
alias deux_pi_relies_et_couronne := two_pi_linked_and_annulus
alias constante_pli_k_arc := fold_constant_k_arc
alias double_egal_carre_ssi_deux := double_eq_square_iff_two
alias double_garde_signe_carre_efface := double_keeps_sign_square_erases
alias pli_restitue_double := fold_restores_double
alias cordeOrientee := orientedChord
alias corde_retourne_au_tour := chord_flips_at_turn
alias wilson_pli_de_la_corde := wilson_fold_of_chord
alias chshLocale := chshLocal
alias bell_borne_separable := bell_separable_bound
alias tarif_lineaire_bob := linear_tariff_bob
alias correlation_sequentielle_arc := sequential_correlation_arc
alias non_signalisation_antipodale := antipodal_no_signalling
alias developpement_somme_carre := expand_sum_sq
alias developpement_diff_carre := expand_diff_sq
alias loi_parallelogramme := parallelogram_identity
alias diagonales_unitaires_somme_quatre := unit_diagonals_sum_four
alias diagonales_carre_orthogonal := orthogonal_square_diagonals
alias chshARC_factorise := chshARC_factored
alias tsirelson_sans_hilbert := tsirelson_without_hilbert
alias tsirelson_atteint_sur_le_carre := tsirelson_attained_on_square
alias table_plafonds_arc := arc_ceiling_table
alias LaFigureFondamentale := TheFoundingFigure
alias la_figure_fondamentale := the_founding_figure

end Bastos.ARC.FigureFondamentale

#print axioms Bastos.ARC.FigureFondamentale.circumdiameter_eq_diagonal
#print axioms Bastos.ARC.FigureFondamentale.two_pi_linked_and_annulus
#print axioms Bastos.ARC.FigureFondamentale.fold_constant_k_arc
#print axioms Bastos.ARC.FigureFondamentale.double_eq_square_iff_two
#print axioms Bastos.ARC.FigureFondamentale.wilson_fold_of_chord
#print axioms Bastos.ARC.FigureFondamentale.bell_separable_bound
#print axioms Bastos.ARC.FigureFondamentale.sequential_correlation_arc
#print axioms Bastos.ARC.FigureFondamentale.antipodal_no_signalling
#print axioms Bastos.ARC.FigureFondamentale.tsirelson_without_hilbert
#print axioms Bastos.ARC.FigureFondamentale.tsirelson_attained_on_square
#print axioms Bastos.ARC.FigureFondamentale.the_founding_figure
