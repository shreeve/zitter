/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundInterval

/-!
# From fractional moments to ordinary nuclear radii
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z s a X : ℝ} {n : ℕ}

theorem tangent_power (hs : 0 < s) (hn : s ≤ (n : ℝ)) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) :
    r ^ s ≤ a ^ s * (1 + s / n * (r ^ n / a ^ n - 1)) := by
  have hp := hs.trans_le hn
  have q : 0 ≤ r ^ n / a ^ n := by positivity
  have j := rpow_one_add_le_one_add_mul_self (show -1 ≤ r ^ n / a ^ n - 1 by linarith)
    (div_nonneg hs.le hp.le) ((div_le_one hp).mpr hn)
  rw [show 1 + (r ^ n / a ^ n - 1) = r ^ n / a ^ n by ring, ← div_pow,
    ← Real.rpow_natCast_mul (div_nonneg hr ha.le),
    mul_div_cancel₀ _ hp.ne', Real.div_rpow hr ha.le, div_pow] at j
  exact (div_le_iff₀' (by positivity : 0 < a ^ s)).mp j

/-- From a bound on a positive integer moment of the charge to the lower
fractional moment in the relativistic estimate, including integrability. -/
theorem size_from_radius (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hs : 0 < s) (hn : s ≤ (n : ℝ))
    (ha : 0 < a) (hx : 2 * (m * μ.real univ) * a ≤ X)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ n) μ)
    (u : (∫ R : ℝ≥0, (R : ℝ) ^ n ∂μ) ≤ μ.real univ * a ^ n) :
    Integrable (fun R : ℝ≥0 => (R : ℝ) ^ s) μ ∧ sizeFactor m (μ.real univ) μ s ≤ X ^ s := by
  let z := μ.real univ
  let F := fun r : ℝ≥0 => a ^ s * (1 + s / n * ((r : ℝ) ^ n / a ^ n - 1))
  have j : Integrable F μ :=
    ((integrable_const 1).add (((i.div_const _).sub (integrable_const 1)).const_mul _)).const_mul _
  have h (r : ℝ≥0) : (r : ℝ) ^ s ≤ F r := tangent_power hs hn ha r.coe_nonneg
  have k : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ s) μ := by
    apply j.mono' (by fun_prop : Measurable (fun R : ℝ≥0 => (R : ℝ) ^ s)).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_of_nonneg (by positivity)]
    exact h r
  have e := integral_mono k j h
  have v : Integrable (fun r : ℝ≥0 => (r : ℝ) ^ n / a ^ n - 1) μ :=
    (i.div_const _).sub (integrable_const _)
  unfold F at e
  rw [integral_const_mul, integral_add (integrable_const _)
    (v.const_mul _), integral_const_mul,
    integral_sub (i.div_const _) (integrable_const _), integral_div, integral_const,
    smul_eq_mul, mul_one] at e
  have w : (∫ R : ℝ≥0, (R : ℝ) ^ n ∂μ) / a ^ n ≤ z :=
    (div_le_iff₀ (by positivity)).mpr u
  have b : electricMoment μ s ≤ a ^ s * z := e.trans
    (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr w))) (by positivity))
  refine ⟨k, le_trans ?_ (Real.rpow_le_rpow (by positivity) hx hs.le)⟩
  rw [sizeFactor, Real.mul_rpow (by positivity) ha.le, div_le_iff₀ hz, mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by positivity)

/-- Lower bound on the gamma normalization using log-convexity of the
gamma function on the positive ray. -/
theorem normalization_floor {p : ℝ} (hp : 1 < p) (hu : p ≤ 2) :
    p * (p - 1) ≤ Gamma (p + 1) := by
  have a : 0 < p - 1 := by linarith
  have v := Gamma_strictAntiOn_Ioc.antitoneOn
    (show p - 1 ∈ Ioc (0 : ℝ) 1 from ⟨a, by linarith⟩) (by simp : (1 : ℝ) ∈ Ioc 0 1)
    (by linarith)
  rw [Gamma_one] at v
  have q := Gamma_add_one a.ne'
  rw [sub_add_cancel] at q
  rw [Gamma_add_one (by linarith : p ≠ 0), q]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right a.le v) (by linarith)

end Zitter.BoundElectron
