/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainHilbert

/-!
# The real part of the lepton polarization above threshold

After subtraction at the singularity, changing to pair speed removes
the apparent pole. Two ordinary logarithms supply the real boundary
value on the cut. The proof also fixes the relative sign of these
logarithms in the numerical cross-check.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {d v z t : ℝ}

theorem speed_sq (hd : 0 < d) (hv : v ≤ d / 4) :
    speed d v ^ 2 = 1 - 4/d * v := by
  exact sq_sqrt (by rw [sub_nonneg]; field_simp; linarith)

theorem speed_lt_one (hd : 0 < d) (hv : 0 < v) : speed d v < 1 := by
  rw [speed,Real.sqrt_lt' zero_lt_one,one_pow]
  exact sub_lt_self 1 (by positivity)

theorem speed_at (hd : 0 < d) (ht : 0 ≤ t) : speed d (d*(1-t^2)/4) = t := by
  rw [speed,show 1 - 4/d*(d*(1-t^2)/4) = t^2 by field_simp; ring,sqrt_sq ht]

private theorem regular_value (hd : 0 < d) (hv : v ∈ Ioo (0 : ℝ) (d / 4)) (ht : 0 ≤ t)
    (hne : t ≠ speed d v) :
    let r := speed d v
    d*t/2 * quotient d v (d*(1-t^2)/4) =
      t^2+(r^2-3) + 2 * pair d v * (1 / (r+t)) := by
  let r := speed d v
  have a : 0 < r := speed_pos hd hv.2
  have b : 0 < r+t := by positivity
  have l : d*(1-t^2)/4 - v = d / 4 * ((r-t)*(r+t)) := by
    rw [mul_comm (r-t),← sq_sub_sq, show r^2 = _ from speed_sq hd hv.2.le]
    field_simp
    ring
  have k : r-t ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  simp only [quotient,l,pair,speed_at hd ht]
  change d*t/2 * ((t * (3-t^2)/2 - r*(3-r^2)/2) / (d / 4*((r-t)*(r+t)))) = _
  change _ = t^2+(r^2-3) + 2 * (r*(3-r^2)/2) * (1/(r+t))
  field_simp
  ring

private theorem regular_area (hz : 0 < z) (c : ℝ) :
    (∫ t in (0:ℝ)..1, t^2+(z^2-3)+c*(1/(z+t))) =
      z^2 - 8/3 + c * (log (1+z) - log z) := by
  have a := (show Continuous (fun t : ℝ => t^2+(z^2-3)) by fun_prop).intervalIntegrable
    (μ := volume) 0 1
  have b : ContinuousOn (fun t : ℝ => c*(1/(z+t))) (Icc 0 1) := by
    have h : ∀ t ∈ Icc (0:ℝ) 1, z+t ≠ 0 := fun _ ht =>
      (add_pos_of_pos_of_nonneg hz ht.1).ne'
    fun_prop (disch := exact h)
  have e : (∫ t in (0:ℝ)..1, 1/(z+t)) = log (1+z) - log z := by
    rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => 1/t) z,add_zero,
      integral_one_div_of_pos hz (by positivity),log_div (by positivity) hz.ne',add_comm]
  rw [intervalIntegral.integral_add a (b.intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_const_mul,e,
    intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_pow _)
      intervalIntegrable_const,integral_pow,intervalIntegral.integral_const,smul_eq_mul]
  norm_num
  ring

/-- For q = 4v/d the logarithm is also log ((1+z)^2/q). -/
def wave (z : ℝ) := log ((1+z)/(1-z))

private theorem combine_log (hd : 0 < d) (hv : v ∈ Ioo (0 : ℝ) (d / 4)) :
    2 * (log (1+speed d v) - log (speed d v)) + (log (d / 4-v) - log v) =
      wave (speed d v) := by
  have a := speed_pos hd hv.2
  have b := sub_pos.mpr (speed_lt_one hd hv.1)
  have c := sub_pos.mpr hv.2
  have e : ((1+speed d v)/speed d v)^2 * ((d / 4-v)/v) =
      (1+speed d v)/(1-speed d v) := by
    have p := hv.1
    have l := speed_sq hd hv.2.le
    field_simp at l ⊢
    nlinarith [congrArg (fun y => y * speed d v) l]
  rw [← log_div (by positivity) a.ne',← log_div c.ne' hv.1.ne',wave,← e,
    log_mul (by positivity) (by exact div_ne_zero c.ne' hv.1.ne'),log_pow]
  norm_num

/-- Exact on the interior of the pair cut. -/
theorem active (hd : d ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) (d / 4)) :
    hilbert (pair d) v = speed d v ^ 2 - 8/3 + pair d v * wave (speed d v) := by
  have a : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1,by linarith [hv.2,hd.2]⟩
  have e : (∫ t in (0:ℝ)..1, d*t/2 * quotient d v (d*(1-t^2)/4)) =
      speed d v ^ 2 - 8/3 +
        2 * pair d v * (log (1+speed d v) - log (speed d v)) := by
    rw [← regular_area (speed_pos hd.1 hv.2)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [off_point (speed d v)] with t ht
    intro m
    rw [uIoc_of_le zero_le_one] at m
    exact regular_value hd.1 hv m.1.le ht
  rw [support_real hd a,speed_integral hd.1,e,← combine_log hd.1 hv]
  ring

end Cut

end Zitter.BubbleChain
