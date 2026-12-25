/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCentral

/-!
# How to recognize the mean-density hypothesis
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {μ : Measure ℝ≥0} {z : ℝ}

/-- Integration across a radial shell verifies the mean-density condition.
The function f includes the angular factor 4π. A central atom is allowed. -/
theorem central_of_density {f : ℝ → ℝ}
    (o : AntitoneOn f (Ioi 0))
    (i : ∀ R : ℝ≥0, IntegrableOn (fun r => f r * r ^ 2) (Ioc 0 (R : ℝ)))
    (v : ∀ R : ℝ≥0, μ.real (Iic R) = μ.real {0} +
      ∫ r in Ioc (0 : ℝ) (R : ℝ), f r * r ^ 2) : Central μ := by
  intro R S h
  have t : (R : ℝ) ≤ S := h
  rcases (NNReal.coe_nonneg R).eq_or_lt with e|p
  · rw [← e, zero_pow (by decide : 3 ≠ 0), mul_zero]
    exact mul_nonneg measureReal_nonneg (by positivity)
  have a := (radial_sq_int R).integrable.const_mul (f R)
  have b := ((radial_sq_int S).mono_set (Ioc_subset_Ioc_left p.le)).integrable.const_mul (f R)
  have c := (i S).mono_set (Ioc_subset_Ioc_left p.le)
  have x := setIntegral_mono_on a (i R) measurableSet_Ioc (fun r hr =>
    mul_le_mul_of_nonneg_right (o hr.1 p hr.2) (sq_nonneg r))
  have y := setIntegral_mono_on c b measurableSet_Ioc (fun r hr =>
    mul_le_mul_of_nonneg_right (o p (p.trans hr.1) hr.1.le) (sq_nonneg r))
  rw [integral_const_mul, ← intervalIntegral.integral_of_le p.le, integral_pow] at x
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (f := fun r : ℝ => r ^ 2) t,
    integral_pow] at y
  norm_num at x y
  rw [v S, v R, ← Ioc_union_Ioc_eq_Ioc p.le t,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (i R) c]
  have l := sub_nonneg.mpr (pow_le_pow_left₀ p.le t 3)
  linarith only [mul_le_mul_of_nonneg_right y (pow_pos p 3).le, mul_le_mul_of_nonneg_right x l,
    mul_nonneg (show 0 ≤ μ.real {0} from measureReal_nonneg) l]

/-- The crossing condition can fail. A shell between two radii is
behind a larger uniform ball at the first radius and ahead at the second. -/
theorem shell_not_crossing (hz : 0 < z) {R : ℝ≥0} (p : 0 < (R : ℝ)) :
    ¬ Crosses (singleShell z R) (filled z (2 * R)) := by
  intro h
  let S : ℝ≥0 := R / 2
  have q : 0 < R := p
  have t : S < R := half_lt_self q
  have j : 0 < (S : ℝ) := show 0 < S from half_pos q
  have k : (R : ℝ) ≤ 2 * R := by linarith
  have g := filled_enclosed hz.le (p.trans_le k)
  have a : (singleShell z R).real (Iic S) = 0 := by
    simp [singleShell, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, not_le.mpr t]
  have b : (singleShell z R).real (Iic R) = z := by
    simp [singleShell, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      ENNReal.toReal_ofReal hz.le]
  have u : (singleShell z R).real (Iic S) < (filled z (2 * R)).real (Iic S) := by
    rw [a, g, min_eq_right (le_trans (show (S : ℝ) ≤ R from t.le) k)]
    positivity
  have w := h S R t.le ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp u)
  have o : (singleShell z R).real (Iic R) ≤ (filled z (2 * R)).real (Iic R) :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr w
  rw [b, g, min_eq_right k, le_div_iff₀ (by positivity)] at o
  linarith only [o, mul_pos hz (pow_pos p 3)]

end Zitter.BoundElectron
