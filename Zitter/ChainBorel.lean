/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainRatio

/-!
# First positive Borel singularity for the exact massive chain

Use the expansion parameter g = N α/(3π) after removing the overall
factor α/π. No resummation is postulated. Dividing the nth magnetic
moment by n! leaves one geometric term and a series analytic for |z| < 3.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

open FormalMultilinearSeries Metric

variable (S : Species) {z : ℂ}

/-- Coefficients after subtracting the leading geometric series. -/
def residual (n : ℕ) : ℂ :=
  ↑((moment S n - principal S n) / (n.factorial : ℝ))

private theorem bound (n : ℕ) : ‖residual S n‖ * 3^n ≤ 1 + error S := by
  have e := error_pos S
  rw [residual, Complex.norm_real, Real.norm_eq_abs]
  cases n with
  | zero =>
    have a : exp (-2 * shift S) ≤ 1 := exp_le_one_iff.mpr (by linarith [shift_pos S])
    rw [moment_zero, principal, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    norm_num only [zero_add, pow_one]
    exact (abs_le.mpr ⟨by linarith,by linarith [exp_pos (-2*shift S)]⟩)
  | succ n =>
    have r := moment_band S n
    have h : 0 < ((n+1).factorial : ℝ) := by positivity
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr r.1) h.le), div_mul_eq_mul_div,
      div_le_iff₀ h]
    have y := (le_div_iff₀ (by positivity : (0 : ℝ) < 3^(n+1))).mp
      (show moment S (n+1) - principal S (n+1) ≤
        error S * ((n+1).factorial : ℝ)/3^(n+1) by linarith only [r.2])
    linarith only [h,y]

private theorem in_radius (hz : ‖z‖ < 3) :
    z ∈ eball (0:ℂ) (ofScalars ℂ (residual S)).radius := by
  have h : (↑(3:NNReal) : ENNReal) ≤ (ofScalars ℂ (residual S)).radius := by
    apply (ofScalars ℂ (residual S)).le_radius_of_bound (1 + error S)
    intro n
    rw [ofScalars_norm]
    simpa using bound S n
  rw [mem_eball, edist_dist, dist_zero_right]
  refine lt_of_lt_of_le ?_ h
  norm_cast
  exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 3)).mpr hz

/-- The analytic part of the Borel transform, defined by its power series. -/
def regular : ℂ → ℂ := (ofScalars ℂ (residual S)).sum

theorem regular_analytic (hz : ‖z‖ < 3) : AnalyticAt ℂ (regular S) z :=
  FormalMultilinearSeries.analyticOnNhd _ (in_radius S hz)

private theorem regular_sum (hz : ‖z‖ < 3) :
    HasSum (fun n => residual S n * z^n) (regular S z) := by
  simpa only [regular, ofScalars_apply_eq, smul_eq_mul] using
    (ofScalars ℂ (residual S)).hasSum (in_radius S hz)

/-- Meromorphic expression for the Borel transform, used away from z = 2. -/
def borel (z : ℂ) := (↑(exp (-2 * shift S)) : ℂ) / (2-z) + regular S z

/-- The continuation is analytic away from 2 inside the larger disk. -/
theorem borel_analytic (hz : ‖z‖ < 3) (hne : z ≠ 2) : AnalyticAt ℂ (borel S) z :=
  (analyticAt_const.div (analyticAt_const.sub analyticAt_id)
    (sub_ne_zero.mpr hne.symm)).add (regular_analytic S hz)

/-- Recover the original Borel series of the massive moments. -/
theorem borel_series (hz : ‖z‖ < 2) :
    HasSum (fun n => (↑(moment S n) : ℂ) / n.factorial * z^n) (borel S z) := by
  have p : ‖z/2‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat, div_lt_one (by norm_num)]
    exact hz
  have g := (hasSum_geometric_of_norm_lt_one p).mul_left
    ((↑(exp (-2*shift S)) : ℂ)/2)
  have e : (↑(exp (-2*shift S)) : ℂ)/2 * (1 - z/2)⁻¹ =
      (↑(exp (-2*shift S)) : ℂ) / (2-z) := by
    rw [show (1:ℂ) - z/2 = (2-z)/2 by ring, inv_div]
    ring
  rw [e] at g
  refine (g.add (regular_sum S (by linarith : ‖z‖ < 3))).congr_fun (fun n => ?_)
  have q : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  unfold residual principal
  push_cast
  rw [div_pow, pow_succ]
  field_simp
  ring

/-- Nonzero coefficient of 1/(2-z) for the exact mass dependence. -/
theorem first_pole :
    Tendsto (fun z : ℂ => (2-z) * borel S z) (𝓝[≠] 2) (𝓝 (↑(exp (-2*shift S)))) ∧
    (↑(exp (-2*shift S)) : ℂ) ≠ 0 := by
  have c := (regular_analytic S (z := 2) (by norm_num)).continuousAt
  have h : Tendsto (fun z : ℂ => (2-z)*regular S z) (𝓝 2) (𝓝 0) := by
    have t : Tendsto (fun z : ℂ => (2-z)*regular S z) (𝓝 2) (𝓝 ((2-2)*regular S 2)) :=
      (tendsto_const_nhds.sub tendsto_id).mul c.tendsto
    simpa using t
  have l := h.const_add (↑(exp (-2*shift S)) : ℂ)
  rw [add_zero] at l
  refine ⟨(l.mono_left nhdsWithin_le_nhds).congr' ?_, by exact_mod_cast (exp_pos _).ne'⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have k := sub_ne_zero.mpr (show z ≠ 2 from hz).symm
  rw [borel, mul_add, mul_div_cancel₀ _ k]

/-- The factorially divided series fails to converge even on the boundary.
Its continuation on the punctured larger disk is a different assertion. -/
theorem borel_exact_disk :
    Summable (fun n => (↑(moment S n) : ℂ) / n.factorial * z^n) ↔ ‖z‖ < 2 := by
  refine ⟨fun hs => ?_, fun h => (borel_series S h).summable⟩
  by_contra! hz
  have h := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at h
  have k : exp (-2*shift S) / 2 ≤ 0 := by
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have a := (relative_error S hn).1
    have b := moment_pos S n
    have q : (0:ℝ) < n.factorial := by positivity
    rw [norm_mul, norm_div, Complex.norm_of_nonneg b.le, Complex.norm_natCast, norm_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hz n) (by positivity))
    unfold principal at a
    rw [pow_succ] at a
    rw [div_mul_eq_mul_div, le_div_iff₀ q]
    field_simp at a
    rw [neg_mul]
    linarith only [a]
  exact (not_le.mpr (by positivity)) k

end Zitter.BubbleChain
