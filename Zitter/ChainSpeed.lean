/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainProduct

/-!
# The actual lepton cut in inverse mass coordinates

At squared mass ratio d the pair speed is sqrt(1-4u/d), extended
by zero past threshold. In the inverse mass variable u the density
is bounded and has a square-root modulus of continuity.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {d u v x y : ℝ}

/-- Pair speed as a function of inverse invariant mass squared in electron units.
Real.sqrt is zero below threshold, as required by the phase space. -/
def speed (d u : ℝ) := √(1 - 4 / d * u)

/-- Single-species density without the overall coupling. -/
def pair (d u : ℝ) := speed d u * (3 - speed d u ^ 2) / 2

theorem continuous_pair (d : ℝ) : Continuous (pair d) := by
  unfold pair speed
  fun_prop

theorem speed_range (hd : 0 < d) (hu : 0 ≤ u) : speed d u ∈ Icc (0 : ℝ) 1 :=
  ⟨sqrt_nonneg _, sqrt_le_one.mpr (sub_le_self _ (by positivity))⟩

theorem pair_ends (hd : 0 < d) :
    pair d 0 = 1 ∧ ∀ u ≥ d/4, pair d u = 0 := by
  constructor
  · norm_num [pair, speed]
  intro u hu
  have p : 1 - 4 / d * u ≤ 0 := by
    rw [sub_nonpos]
    field_simp
    linarith
  simp [pair, speed, Real.sqrt_eq_zero_of_nonpos p]

theorem pair_bound (hd : 0 < d) (hu : 0 ≤ u) : |pair d u| ≤ 2 := by
  have a := (speed_range hd hu).1
  have b := (speed_range hd hu).2
  have c : speed d u ^ 2 ≤ 1 := pow_le_one₀ a b
  have e : 0 ≤ 3 - speed d u ^ 2 := by linarith
  rw [pair, abs_of_nonneg (by positivity)]
  linarith [mul_le_of_le_one_left e b, sq_nonneg (speed d u)]

private theorem root_one : √x - √y ≤ √|x-y| := by
  rcases le_total x y with h | h
  · exact (sub_nonpos.mpr (sqrt_le_sqrt h)).trans (sqrt_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total y 0 with l | l
  · exact (sub_le_self _ (sqrt_nonneg _)).trans (sqrt_le_sqrt (by linarith))
  have e := mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg y)
  nlinarith [sq_sqrt l, sq_sqrt (l.trans h), sq_sqrt (sub_nonneg.mpr h),
    sqrt_nonneg (x-y)]

private theorem root_modulus (x y : ℝ) : |√x - √y| ≤ √|x-y| := by
  refine abs_le.mpr ⟨neg_le.mp ?_,root_one⟩
  rw [neg_sub, abs_sub_comm x y]
  exact root_one

theorem pair_modulus (hd : 0 < d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |pair d u - pair d v| ≤ 2 * √(4 / d) * √|u - v| := by
  have e : |speed d u - speed d v| ≤ √(4/d) * √|u-v| := by
    refine root_modulus _ _ |>.trans_eq ?_
    rw [show 1 - 4/d*u - (1-4/d*v) = 4/d*(v-u) by ring, abs_mul,
      abs_of_pos (show 0 < 4/d by positivity), abs_sub_comm v u,
      sqrt_mul (by positivity)]
  obtain ⟨a,b⟩ := speed_range hd hu
  obtain ⟨c,g⟩ := speed_range hd hv
  have m : |(3-speed d u^2-speed d u*speed d v-speed d v^2)/2| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul b g c zero_le_one]
  rw [show pair d u - pair d v =
    (3-speed d u^2-speed d u*speed d v-speed d v^2)/2 * (speed d u-speed d v)
      by unfold pair; ring, abs_mul, mul_assoc]
  exact mul_le_mul m e (abs_nonneg _) (by norm_num)


/-- The lepton speed substitution includes the full Jacobian. -/
theorem pair_test (hd : d ∈ Ioc (0 : ℝ) 1) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    (∫ v in Icc (0 : ℝ) 1, pair d v * w v) =
      ∫ z in (0:ℝ)..1, d*z^2*(3-z^2)/4 * w (d*(1-z^2)/4) := by
  let f (v : ℝ) := pair d v * w v
  let g (z : ℝ) := d*(1-z^2)/4
  let j (z : ℝ) := -d*z/2
  have p := hd.1
  have d0 : 0 ≤ d/4 := by linarith
  have d1 : d/4 ≤ 1 := by linarith [hd.2]
  have c : ContinuousOn f (Icc 0 1) := (continuous_pair d).continuousOn.mul hw
  have i := (c.mono (Icc_subset_Icc le_rfl d1)).intervalIntegrable_of_Icc
    (μ := volume) d0
  have l := (c.mono (Icc_subset_Icc d0 le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) d1
  have a : (∫ v in d/4..1, f v) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro v hv
    rw [uIcc_of_le d1] at hv
    simp [f, (pair_ends hd.1).2 v hv.1]
  have der (z : ℝ) (_ : z ∈ uIcc (0:ℝ) 1) : HasDerivAt g (j z) z := by
    refine (((((hasDerivAt_id' z).fun_pow 2).const_sub 1).const_mul d).div_const 4).congr_deriv ?_
    simp only [j, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have cont : ContinuousOn f (g '' uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine c.mono ?_
    rintro _ ⟨z,hz,rfl⟩
    have q := pow_le_one₀ hz.1 hz.2 (n := 2)
    unfold g
    constructor <;> nlinarith [mul_nonneg p.le (sq_nonneg z)]
  have e := intervalIntegral.integral_comp_mul_deriv' der
    ((by unfold j; fun_prop : Continuous j).continuousOn) cont
  rw [show g 0 = d/4 by simp [g], show g 1 = 0 by simp [g]] at e
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals i l, a, add_zero,
    intervalIntegral.integral_symm, ← e, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr (fun z hz => ?_)
  rw [uIcc_of_le zero_le_one] at hz
  have s : speed d (g z) = z := by
    rw [speed, show 1 - 4/d*g z = z^2 by unfold g; field_simp; ring, sqrt_sq hz.1]
  simp only [Function.comp_apply, f, pair, s, j]
  unfold g
  ring

/-- Inverse invariant mass maps the entire physical cut to a compact interval.
Use exactly the renormalized polarization computed by the inner loop. -/
theorem pair_dispersion (hd : d ∈ Ioc (0 : ℝ) 1) (hx : 0 < x) :
    (∫ v in Icc (0 : ℝ) 1, pair d v / (v + 1/x)) = vpLog (d*x) := by
  have c : ContinuousOn (fun v : ℝ => (v + 1/x)⁻¹) (Icc 0 1) :=
    (continuous_id'.add (continuous_const (y := 1/x))).continuousOn.inv₀
      (fun v hv => (add_pos_of_nonneg_of_pos hv.1 (by positivity)).ne')
  have e := pair_test hd c
  simp only [← div_eq_mul_inv] at e
  rw [e, ← polarization_dispersion (mul_pos hd.1 hx).le, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr (fun z _ => ?_)
  rw [response, show d*(1-z^2)/4 + 1/x = (4+d*x*(1-z^2))/(4*x) by field_simp; ring,
    div_div_eq_mul_div]
  congr 1
  ring

theorem pair_area (hd : d ∈ Ioc (0 : ℝ) 1) :
    (∫ v in Icc (0 : ℝ) 1, pair d v) = d/5 := by
  have e := pair_test hd (continuousOn_const (c := (1 : ℝ)))
  simp only [mul_one] at e
  have q (z : ℝ) : d*z^2*(3-z^2)/4 = d/4*(3*z^2-z^4) := by ring
  simp_rw [e,q]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun z : ℝ => 3*z^2)).intervalIntegrable _ _)
    (intervalIntegral.intervalIntegrable_pow _), intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  ring

end Cut

end Zitter.BubbleChain
