/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex ; compilation Lean 4.32.0, Mathlib 81a5d257.
-/
/-
  Étape 15 du plan : la poutre par la montée de niveau.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0. La montée de niveau est la
  couche 5 de l'auteur (ETAT_Yang_Mills_2026-12-01, hypothèse H) : « le précédent pousse
  sur le suivant ; il ne s'ajoute jamais, il revient, un tour plus haut ».
  Dépôt yang-mills-group/OpenAI-YM-20261028, révision 3456e5e, Lean 4.32.

  Ce que l'étape démontre : une réduction, sans rien supposer en douce. PasGardeNorm,
  uniforme en maille et en volume, découle de deux énoncés nommés :
   - la paroi : au premier tour, la contraction hors du vide est au plus q₀ < 1 pour tout volume ;
   - la montée : à chaque tour et chaque volume, q̃(N+1)^L ≤ q̃(N), où L est leur bloc impair.

  Argument (arithmétique de la montée).
  Soit d = log(1/q₀)/a(0). Récurrence sur N : q̃(N, p) ≤ 1/exp(d · a(N)).
  - N = 0 : 1/exp(d · a(0)) = q₀, et la paroi donne q̃(0, p) ≤ q₀.
  - Pas : a(N) = L · a(N+1) (leur calendrier : le dénominateur est multiplié par le bloc).
    q̃(N+1)^L ≤ q̃(N) ≤ 1/exp(d · a(N)) = (1/exp(d · a(N+1)))^L, et la racine L-ième est
    croissante (L ≥ 1), donc q̃(N+1) ≤ 1/exp(d · a(N+1)).
  Puis `pasGardeNorm_iff`.
-/
import Etape14

noncomputable section
namespace Bastos.ARC.Etape15
open YangMills MeasureTheory Bastos.ARC.V4

/-- Le bloc du calendrier donne le rapport exact de deux mailles successives. -/
theorem maille_eq_bloc_mul_maille_suivante (S : YM.Schedule) (N : ℕ) :
    S.a N = ((S.block N).val : ℝ) * S.a (N + 1) := by
  have hL : (0 : ℝ) < (S.block N).val := by exact_mod_cast (S.block N).property
  rw [S.a_step, mul_comm, div_mul_cancel₀ _ hL.ne']

/-- La poutre, réduite à la paroi et à la montée de niveau. -/
theorem poutre_par_la_montee {g : GaugeGroup} (C : YM.Family g.core)
    (hb : ∀ N p, 0 ≤ C.beta N p) (q0 : ℝ) (hq0 : 0 < q0) (hq01 : q0 < 1)
    (paroi : ∀ p, contractionNorm (Bastos.ARC.Etape13.videConstruit C hb) 0 p ≤ ENNReal.ofReal q0)
    (montee : ∀ N p,
      contractionNorm (Bastos.ARC.Etape13.videConstruit C hb) (N + 1) p ^ (C.S.block N).val
        ≤ contractionNorm (Bastos.ARC.Etape13.videConstruit C hb) N p) :
    PasGardeNorm (Bastos.ARC.Etape13.videConstruit C hb) (Real.log (1 / q0) / C.S.a 0) := by
  let d := Real.log (1 / q0) / C.S.a 0
  let b (N : ℕ) := 1 / Real.exp (d * C.S.a N)
  have hb0 : b 0 = q0 := by
    have hratio : 1 < 1 / q0 := (lt_div_iff₀ hq0).mpr (by simpa using hq01)
    dsimp only [b, d]
    rw [div_mul_cancel₀ _ (C.S.a_pos 0).ne', Real.exp_log (zero_lt_one.trans hratio)]
    simp
  have hstep (N : ℕ) : b N = b (N + 1) ^ (C.S.block N).val := by
    have hscale : d * C.S.a N = (C.S.block N).val * (d * C.S.a (N + 1)) := by
      calc
        d * C.S.a N = d * ((C.S.block N).val * C.S.a (N + 1)) :=
          congrArg (d * ·) (maille_eq_bloc_mul_maille_suivante C.S N)
        _ = _ := by ring
    simp only [b, hscale, Real.exp_nat_mul, one_div, inv_pow]
  apply (pasGardeNorm_iff _ _).mpr
  intro N p
  change _ ≤ ENNReal.ofReal (b N)
  induction N with
  | zero => simpa only [hb0] using paroi p
  | succ N ih =>
    have hL : (0 : ℝ) < (C.S.block N).val := by exact_mod_cast (C.S.block N).property
    apply (ENNReal.strictMono_rpow_of_pos hL).le_iff_le.mp
    simp only [ENNReal.rpow_natCast]
    calc
      _ ≤ _ := montee N p
      _ ≤ ENNReal.ofReal (b N) := ih
      _ = _ := by
        rw [hstep N, ENNReal.ofReal_pow (show 0 ≤ b (N + 1) by dsimp [b]; positivity)]

end Bastos.ARC.Etape15

#print axioms Bastos.ARC.Etape15.poutre_par_la_montee
