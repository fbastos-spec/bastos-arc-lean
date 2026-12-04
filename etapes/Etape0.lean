/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 0 du corpus ARC : la Figure fondamentale, le pli k_arc = 1/2 et le plafond
  de Tsirelson 2√2 sans espace de Hilbert.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.
  Compatible avec Lean 4.32.0 (Mathlib 81a5d257) et Lean 4 Web (live.lean-lang.org).

  Pièces du corpus :
  - Volume 2 : La Figure (deux cercles concentriques, carré tangent, diamètre circonscrit √2,
    distinction entre le double 2x qui garde le signe et le carré x² qui l'efface) ;
  - Emergence of Quantum Correlations via Sequential Geometric Projection (v4.1) :
    tarif linéaire de lecture, corrélation du singulet -⟨a, b⟩ sans espace de Hilbert,
    non-signalisation antipodale et plafond de Tsirelson 2√2 par la géométrie du carré ;
  - Pont direct vers l'Étape 22 (Yang–Mills) : le profil de Wilson 1 - cos θ est le pli (1/2)
    du carré de la corde orientée 2·sin(θ/2).

  Rien n'est mis en hypothèse cachée : seules les structures euclidiennes standard de Mathlib
  sont utilisées, sans espace de Hilbert complexe ni règle de Born postulée.
-/
import BastosARC
import Mathlib

noncomputable section
namespace Bastos.ARC.FigureFondamentale

/-! ### 1. La Figure fondamentale : deux cercles concentriques, un carré tangent et √2 -/

/-- Côté du carré tangent au cercle intérieur de rayon r. -/
def coteCarre (r : ℝ) : ℝ := 2 * r

/-- Rayon R du cercle extérieur circonscrit passant par les quatre sommets du carré. -/
def rayonCirconscrit (r : ℝ) : ℝ := r * Real.sqrt 2

/-- Aire d'un disque de rayon r. -/
def aireDisque (r : ℝ) : ℝ := Real.pi * r ^ 2

/-- Opérateur fermé : le carré de √2 restitue exactement 2. -/
theorem racine_deux_carre : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

/-- Du centre à chaque sommet du carré tangent : r² + r² = R². -/
theorem pythagore_sommets (r : ℝ) :
    r ^ 2 + r ^ 2 = rayonCirconscrit r ^ 2 := by
  unfold rayonCirconscrit
  rw [mul_pow, racine_deux_carre]
  ring

/-- Le diamètre 2R du cercle circonscrit coïncide avec la diagonale c·√2 du carré. -/
theorem diametre_circonscrit_eq_diagonale (r : ℝ) :
    2 * rayonCirconscrit r = coteCarre r * Real.sqrt 2 := by
  unfold rayonCirconscrit coteCarre
  ring

/-- Pythagore sur le carré entier : c² + c² = (2R)². -/
theorem diagonale_carre_pythagore (r : ℝ) :
    coteCarre r ^ 2 + coteCarre r ^ 2 = (2 * rayonCirconscrit r) ^ 2 := by
  rw [diametre_circonscrit_eq_diagonale, mul_pow, racine_deux_carre]
  ring

/-- π ne vient pas seul : le disque extérieur vaut 2πr², relié au disque intérieur πr²
    par R = r√2, et la couronne entre les deux cercles a la même aire que le disque inscrit. -/
theorem deux_pi_relies_et_couronne (r : ℝ) :
    aireDisque (rayonCirconscrit r) = 2 * aireDisque r ∧
    aireDisque (rayonCirconscrit r) - aireDisque r = aireDisque r := by
  unfold aireDisque rayonCirconscrit
  rw [mul_pow, racine_deux_carre]
  constructor <;> ring

/-- Constante de pli k_arc = 1/2 : rapport d'inscription des aires des deux disques. -/
theorem constante_pli_k_arc (r : ℝ) (hr : r ≠ 0) :
    aireDisque r / aireDisque (rayonCirconscrit r) = 1 / 2 := by
  rw [(deux_pi_relies_et_couronne r).1]
  have ha : aireDisque r ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hr)
  field_simp <;> ring

/-! ### 2. Le double (2x), le carré (x²) et le pont vers Wilson (Étape 22) -/

/-- Sur les réels non nuls, le double et le carré ne coïncident qu'au point unique x = 2. -/
theorem double_egal_carre_ssi_deux (x : ℝ) (hx : x ≠ 0) :
    x ^ 2 = 2 * x ↔ x = 2 := by
  constructor
  · intro h
    have hfac : x * (x - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h0 | h2
    · exact absurd h0 hx
    · linarith
  · rintro rfl
    norm_num

/-- Le double conserve le signe d'orientation ; le carré l'efface. -/
theorem double_garde_signe_carre_efface (x : ℝ) :
    2 * (-x) = -(2 * x) ∧ (-x) ^ 2 = x ^ 2 := by
  constructor <;> ring

/-- Diviser l'aire c² par le demi-côté c/2 (pli 1/2) restitue le double linéaire 2c. -/
theorem pli_restitue_double (c : ℝ) (hc : c ≠ 0) :
    c ^ 2 / (c / 2) = 2 * c := by
  field_simp <;> ring

/-- Corde orientée sur le cercle unité : conserve le signe du demi-angle (le bit du tour). -/
def cordeOrientee (θ : ℝ) : ℝ := 2 * Real.sin (θ / 2)

/-- Un tour complet de 2π retourne le signe de la corde orientée. -/
theorem corde_retourne_au_tour (θ : ℝ) :
    cordeOrientee (θ + 2 * Real.pi) = - cordeOrientee θ := by
  unfold cordeOrientee
  rw [show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring, Real.sin_add_pi]
  ring

/-- Pont direct vers l'Étape 22 : le profil angulaire de Wilson 1 - cos θ est le pli (1/2)
    du carré de la corde orientée, opération qui efface le signe du tour. -/
theorem wilson_pli_de_la_corde (θ : ℝ) :
    1 - Real.cos θ = (1 / 2) * cordeOrientee θ ^ 2 := by
  have hw : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  rw [hw]
  unfold cordeOrientee
  ring

/-! ### 3. Signature séparable de Bell : lecture confinée aux arêtes du carré (|S| ≤ 2) -/

/-- Combinaison CHSH pour quatre réponses locales factorisées a0, a1, b0, b1 ∈ [-1, 1]. -/
def chshLocale (a0 a1 b0 b1 : ℝ) : ℝ :=
  a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1

/-- Sous l'hypothèse de séparabilité locale bornée par le côté unitaire 1, |CHSH| ≤ 2. -/
theorem bell_borne_separable (a0 a1 b0 b1 : ℝ)
    (ha0 : |a0| ≤ 1) (ha1 : |a1| ≤ 1) (hb0 : |b0| ≤ 1) (hb1 : |b1| ≤ 1) :
    |chshLocale a0 a1 b0 b1| ≤ 2 := by
  obtain ⟨ha0l, ha0u⟩ := abs_le.mp ha0
  obtain ⟨ha1l, ha1u⟩ := abs_le.mp ha1
  obtain ⟨hb0l, hb0u⟩ := abs_le.mp hb0
  obtain ⟨hb1l, hb1u⟩ := abs_le.mp hb1
  unfold chshLocale
  apply abs_le.mpr
  constructor
  · by_cases hp : 0 ≤ b0 + b1 <;> by_cases hm : 0 ≤ b0 - b1 <;> nlinarith
  · by_cases hp : 0 ≤ b0 + b1 <;> by_cases hm : 0 ≤ b0 - b1 <;> nlinarith

/-! ### 4. Protocole séquentiel ARC : tarif linéaire, corrélation -⟨a, b⟩ et non-signalisation -/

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

/-- Bilan du tarif linéaire uniforme (densité 1/2 sur [-1, 1], issue de la projection
    cylindrique d'Archimède sur S²) : [-1, u) de longueur u + 1 donne +1 et (u, 1] de
    longueur 1 - u donne -1, ce qui restitue exactement la projection linéaire u. -/
theorem tarif_lineaire_bob (u : ℝ) :
    (1 / 2 : ℝ) * ((u - (-1)) * 1 + (1 - u) * (-1)) = u := by
  ring

/-- Corrélation séquentielle ARC sans espace de Hilbert : avec la mise à jour relationnelle
    λ' = (-A) • a conservant le spin nul et A² = 1 (hors de l'équateur de mesure nulle),
    la réponse moyenne conditionnelle restitue exactement -⟨a, b⟩. -/
theorem correlation_sequentielle_arc (a b : E) (A : ℝ) (hA : A ^ 2 = 1) :
    A * inner ℝ b ((-A) • a) = - inner ℝ a b := by
  rw [inner_smul_right, sym_inner b a]
  linear_combination - (inner ℝ a b) * hA

/-- Non-signalisation : par symétrie antipodale A(-λ) = -A(λ), la marginale de Bob sur
    chaque paire {λ, -λ} est identiquement nulle quel que soit le réglage a choisi par Alice. -/
theorem non_signalisation_antipodale (a b : E) (A : ℝ) :
    inner ℝ b ((-A) • a) + inner ℝ b ((-(-A)) • a) = 0 := by
  rw [inner_smul_right, inner_smul_right]
  ring

/-! ### 5. Le plafond de Tsirelson 2√2 sans espace de Hilbert -/

/-- Corrélation géométrique du singulet issue du protocole séquentiel ARC. -/
def correlationARC (a b : E) : ℝ := - inner ℝ a b

/-- Fonctionnelle CHSH géométrique sur un espace euclidien réel quelconque. -/
def chshARC (a0 a1 b0 b1 : E) : ℝ :=
  correlationARC a0 b0 + correlationARC a0 b1 + correlationARC a1 b0 - correlationARC a1 b1

theorem developpement_somme_carre (x y : E) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := by
  rw [← inner_self_norm_sq (x + y), ← inner_self_norm_sq x, ← inner_self_norm_sq y,
      inner_add_left, inner_add_r, inner_add_r, sym_inner y x]
  ring

theorem developpement_diff_carre (x y : E) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
  rw [sub_eq_add_neg, developpement_somme_carre, inner_neg_r, norm_neg]
  ring

/-- Loi du parallélogramme : la somme des carrés des diagonales vaut deux fois la somme
    des carrés des côtés. -/
theorem loi_parallelogramme (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [developpement_somme_carre, developpement_diff_carre]
  ring

/-- Pour deux axes unitaires b0 et b1, la somme des carrés des diagonales vaut exactement 4. -/
theorem diagonales_unitaires_somme_quatre (b0 b1 : E) (hb0 : ‖b0‖ = 1) (hb1 : ‖b1‖ = 1) :
    ‖b0 + b1‖ ^ 2 + ‖b0 - b1‖ ^ 2 = 4 := by
  rw [loi_parallelogramme, hb0, hb1]
  norm_num

/-- Lorsque b0 et b1 forment les côtés orthogonaux d'un carré unitaire, chaque diagonale
    a un carré égal à 2 (longueur √2 de la Figure fondamentale). -/
theorem diagonales_carre_orthogonal (b0 b1 : E)
    (hb0 : ‖b0‖ = 1) (hb1 : ‖b1‖ = 1) (hperp : inner ℝ b0 b1 = 0) :
    ‖b0 + b1‖ ^ 2 = 2 ∧ ‖b0 - b1‖ ^ 2 = 2 := by
  rw [developpement_somme_carre, developpement_diff_carre, hb0, hb1, hperp]
  constructor <;> norm_num

theorem chshARC_factorise (a0 a1 b0 b1 : E) :
    chshARC a0 a1 b0 b1 = - (inner ℝ a0 (b0 + b1) + inner ℝ a1 (b0 - b1)) := by
  unfold chshARC correlationARC
  rw [inner_add_r, sub_eq_add_neg b0 b1, inner_add_r, inner_neg_r]
  ring

/-- Théorème de Tsirelson sans espace de Hilbert : pour quatre directions unitaires d'un
    espace euclidien réel, la corrélation séquentielle ARC est plafonnée par 2√2. -/
theorem tsirelson_sans_hilbert (a0 a1 b0 b1 : E)
    (ha0 : ‖a0‖ = 1) (ha1 : ‖a1‖ = 1) (hb0 : ‖b0‖ = 1) (hb1 : ‖b1‖ = 1) :
    |chshARC a0 a1 b0 b1| ≤ 2 * Real.sqrt 2 := by
  have h0 : ‖inner ℝ a0 (b0 + b1)‖ ≤ ‖a0‖ * ‖b0 + b1‖ := norm_inner_le_norm a0 (b0 + b1)
  rw [Real.norm_eq_abs, ha0, one_mul] at h0
  have h1 : ‖inner ℝ a1 (b0 - b1)‖ ≤ ‖a1‖ * ‖b0 - b1‖ := norm_inner_le_norm a1 (b0 - b1)
  rw [Real.norm_eq_abs, ha1, one_mul] at h1
  obtain ⟨h0l, h0u⟩ := abs_le.mp h0
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  have hS : |chshARC a0 a1 b0 b1| ≤ ‖b0 + b1‖ + ‖b0 - b1‖ := by
    rw [chshARC_factorise]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hB0 : 0 ≤ 2 * Real.sqrt 2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)
  have hB2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, racine_deux_carre]; norm_num
  have huv2 : (‖b0 + b1‖ + ‖b0 - b1‖) ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (‖b0 + b1‖ - ‖b0 - b1‖),
               diagonales_unitaires_somme_quatre b0 b1 hb0 hb1]
  have hsum : ‖b0 + b1‖ + ‖b0 - b1‖ ≤ 2 * Real.sqrt 2 := by
    rcases le_or_gt (‖b0 + b1‖ + ‖b0 - b1‖) (2 * Real.sqrt 2) with hle | hgt
    · exact hle
    · exfalso
      nlinarith [hB0, hB2, huv2]
  exact hS.trans hsum

/-- Saturation géométrique sur la Figure fondamentale : dès que e1 et e2 forment deux côtés
    unitaires orthogonaux d'un carré, orienter Alice selon les deux diagonales circonscrites
    atteint exactement 2√2 et franchit strictement le plafond séparable 2 de Bell. -/
theorem tsirelson_atteint_sur_le_carre (e1 e2 : E)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (hperp : inner ℝ e1 e2 = 0) :
    ∃ a0 a1 : E, ‖a0‖ = 1 ∧ ‖a1‖ = 1 ∧
      chshARC a0 a1 e1 e2 = 2 * Real.sqrt 2 ∧ 2 < chshARC a0 a1 e1 e2 := by
  let s := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := racine_deux_carre
  have hs_ne : s ≠ 0 := by
    intro hz; rw [hz] at hs2; norm_num at hs2
  have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg 2) (Ne.symm hs_ne)
  have hdiag := diagonales_carre_orthogonal e1 e2 he1 he2 hperp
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
    rw [chshARC_factorise]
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

/-! ### 6. Synthèse arithmétique de la table ARC et réunion -/

/-- Décomposition structurelle ARC : 4 configurations × pli (1/2) × (côté 1 vs diamètre √2),
    et moyenne géométrique exacte (2√2)² = 2 × 4 entre Bell (2) et non-signalisation (4). -/
theorem table_plafonds_arc :
    4 * (1 / 2 : ℝ) * 1 = 2 ∧
    4 * (1 / 2 : ℝ) * Real.sqrt 2 = 2 * Real.sqrt 2 ∧
    (2 * Real.sqrt 2) ^ 2 = 2 * 4 := by
  refine ⟨by norm_num, by ring, ?_⟩
  rw [mul_pow, racine_deux_carre]
  norm_num

structure LaFigureFondamentale : Prop where
  diametre_diagonale : ∀ r : ℝ, 2 * rayonCirconscrit r = coteCarre r * Real.sqrt 2
  deux_pi_et_couronne : ∀ r : ℝ,
    aireDisque (rayonCirconscrit r) = 2 * aireDisque r ∧
    aireDisque (rayonCirconscrit r) - aireDisque r = aireDisque r
  pli_k_arc : ∀ r : ℝ, r ≠ 0 → aireDisque r / aireDisque (rayonCirconscrit r) = 1 / 2
  double_vs_carre : ∀ x : ℝ, x ≠ 0 → (x ^ 2 = 2 * x ↔ x = 2)
  wilson_pli_corde : ∀ θ : ℝ, 1 - Real.cos θ = (1 / 2) * cordeOrientee θ ^ 2
  bell_separable : ∀ a0 a1 b0 b1 : ℝ,
    |a0| ≤ 1 → |a1| ≤ 1 → |b0| ≤ 1 → |b1| ≤ 1 → |chshLocale a0 a1 b0 b1| ≤ 2
  tsirelson_euclidien : ∀ (a0 a1 b0 b1 : PiLp 2 (fun _ : Fin 3 => ℝ)),
    ‖a0‖ = 1 → ‖a1‖ = 1 → ‖b0‖ = 1 → ‖b1‖ = 1 →
    |chshARC a0 a1 b0 b1| ≤ 2 * Real.sqrt 2

theorem la_figure_fondamentale : LaFigureFondamentale where
  diametre_diagonale := diametre_circonscrit_eq_diagonale
  deux_pi_et_couronne := deux_pi_relies_et_couronne
  pli_k_arc := constante_pli_k_arc
  double_vs_carre := double_egal_carre_ssi_deux
  wilson_pli_corde := wilson_pli_de_la_corde
  bell_separable := bell_borne_separable
  tsirelson_euclidien := tsirelson_sans_hilbert

end Bastos.ARC.FigureFondamentale

#print axioms Bastos.ARC.FigureFondamentale.diametre_circonscrit_eq_diagonale
#print axioms Bastos.ARC.FigureFondamentale.deux_pi_relies_et_couronne
#print axioms Bastos.ARC.FigureFondamentale.constante_pli_k_arc
#print axioms Bastos.ARC.FigureFondamentale.double_egal_carre_ssi_deux
#print axioms Bastos.ARC.FigureFondamentale.wilson_pli_de_la_corde
#print axioms Bastos.ARC.FigureFondamentale.bell_borne_separable
#print axioms Bastos.ARC.FigureFondamentale.correlation_sequentielle_arc
#print axioms Bastos.ARC.FigureFondamentale.non_signalisation_antipodale
#print axioms Bastos.ARC.FigureFondamentale.tsirelson_sans_hilbert
#print axioms Bastos.ARC.FigureFondamentale.tsirelson_atteint_sur_le_carre
#print axioms Bastos.ARC.FigureFondamentale.la_figure_fondamentale
