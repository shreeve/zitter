/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenInputMass

/-!
# The regulated equation of Roberts and Williams

Roberts and Williams, hep-ph/9403224, Eqs. (4.14)-(4.16), with one
species and infrared regulator μ = B(0). We measure energy in units
B(0) = 1. Multiplication of their polarization ω by 3π/α gives
W = s - log(1+x) where s = 3π/α + T. The coefficient of B' is
invariant under this constant rescaling. W' and W'' in that coefficient
are derivatives with respect to log x.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

/-- Coefficient of the first derivative in Eq. (4.15), with arguments
ω, its first and its second logarithmic derivatives. -/
def rwCoeff (u v z : ℝ) := 1 + (u + v) / u *
  (1 + v / (u + v) - u * (v + z) / (u + v) ^ 2)

/-- Value of the coefficient for the regulated logarithm. -/
def rwFirst (s x : ℝ) :=
  rwCoeff (logScreen s x) (-logSlope x) (-x / (1 + x) ^ 2)

/-- Nonlinear mass coefficient D in the same equation. -/
def rwWeight (s : ℝ) := screenWeight (logScreen s) logSlope

variable {s T x : ℝ}

theorem rw_coeff_rescale {u v z k : ℝ} (hk : 0 < k) :
    rwCoeff (k * u) (k * v) (k * z) = rwCoeff u v z := by
  unfold rwCoeff
  rw [← mul_add, ← mul_add, mul_pow]
  field_simp

theorem rw_log_deriv (s : ℝ) (hx : 0 < x) :
    HasDerivAt (logScreen s) (-logSlope x / x) x ∧
    HasDerivAt (fun y => -logSlope y) ((-x / (1 + x) ^ 2) / x) x := by
  have hh : 0 < 1 + x := by positivity
  have hi := hasDerivAt_id' x
  constructor
  · refine (((hi.const_add 1).log hh.ne').const_sub s).congr_deriv ?_
    unfold logSlope
    field_simp
  · refine (hi.fun_div (hi.const_add 1) hh.ne').neg.congr_deriv ?_
    field_simp
    ring

theorem rw_log_bound (ht : 0 ≤ T) (ha : 2 ≤ s - T) (hx : x ∈ Icc 0 (exp T)) :
    1 ≤ logScreen s x := by
  have he : logScreen s (exp T) ≤ logScreen s x := sub_le_sub_left
    (log_le_log (by linarith [hx.1]) (by linarith [hx.2])) _
  have hh := one_div_le_one_div_of_le zero_lt_one (one_le_exp ht)
  linarith [(log_screen_tail s T).1]

theorem rw_slope_range (hx : 0 ≤ x) : logSlope x ∈ Ico 0 1 := by
  have hv : 0 < 1 + x := by positivity
  exact ⟨div_nonneg hx hv.le, (div_lt_one hv).mpr (by linarith)⟩

theorem rw_weight_pos (hx : 0 ≤ x) (hw : 1 ≤ logScreen s x) : 0 < rwWeight s x := by
  have hu : 0 < logScreen s x := by linarith
  have hh := sub_pos.mpr ((rw_slope_range hx).2.trans_le hw)
  unfold rwWeight screenWeight
  positivity

theorem rw_weight_cont (ht : 0 ≤ T) (ha : 2 ≤ s - T) :
    ContinuousOn (rwWeight s) (Icc 0 (exp T)) := by
  have hw : ContinuousOn (logScreen s) (Icc 0 (exp T)) :=
    continuousOn_const.sub ((continuousOn_const.add continuousOn_id).log
      (fun x hx => (by linarith [hx.1] : 0 < 1 + x).ne'))
  have hh : ContinuousOn logSlope (Icc 0 (exp T)) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun x hx => (by linarith [hx.1] : 0 < 1 + x).ne')
  exact (continuousOn_const.mul (hw.sub hh)).div (hw.pow 2) fun _ hx =>
    (sq_pos_of_pos (zero_lt_one.trans_le (rw_log_bound ht ha hx))).ne'

/-- The logarithmic derivative of D explains the full first-order
coefficient printed in Eq. (4.15). -/
theorem rw_weight_deriv (hx : 0 < x) (hw : 1 ≤ logScreen s x) :
    HasDerivAt (rwWeight s) ((2 - rwFirst s x) * rwWeight s x / x) x := by
  have hu := zero_lt_one.trans_le hw
  have hh := sub_pos.mpr ((rw_slope_range hx.le).2.trans_le hw)
  obtain ⟨d, e⟩ := rw_log_deriv s hx
  have he : HasDerivAt logSlope (-((-x / (1 + x) ^ 2) / x)) x := by
    convert e.neg using 1
    ext y
    simp
  refine (((d.sub he).const_mul 2.25).fun_div (d.fun_pow 2) (sq_pos_of_pos hu).ne').congr_deriv ?_
  unfold rwWeight screenWeight rwFirst rwCoeff
  simp only [Pi.sub_apply, ← sub_eq_add_neg]
  field_simp
  ring

/-- Regulated one-species boundary problem from Eqs. (4.14)-(4.16)
in units B(0)=1. Here P is dB/dx. The endpoint requirement on the
weighted derivative includes the zero infrared limit and the continuous
left trace at the cutoff. The band s ≥ 107, s - T ≥ 2 specifies the
regime studied, keeping the kernel positive on the full interval. -/
structure RWGap (s T : ℝ) (B P : ℝ → ℝ) : Prop where
  weak : 107 ≤ s
  duration : 0 ≤ T
  band : 2 ≤ s - T
  mass : ContinuousOn B (Icc 0 (exp T))
  positive : ∀ x ∈ Icc 0 (exp T), 0 < B x
  norm : B 0 = 1
  trace : ContinuousOn (fun x => x ^ 2 * P x) (Icc 0 (exp T))
  db : ∀ x ∈ Ioo 0 (exp T), HasDerivAt B (P x) x
  ode : ∀ x ∈ Ioo 0 (exp T), HasDerivAt P
    (-(rwFirst s x * P x + rwWeight s x * B x / (x + B x ^ 2)) / x) x
  uv : (logScreen s (exp T) - logSlope (exp T)) * B (exp T) +
    logScreen s (exp T) * exp T * P (exp T) = 0

end Zitter.MassScale
