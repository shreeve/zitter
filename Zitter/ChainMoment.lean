/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainProfile

/-!
# Explicit bounds for every moment

In logarithmic coordinates the magnetic weight becomes exp(-2t).
The translated ramp has exact positive moments. The error in the nth
moment has a stricter exponential bound after division by n!.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable (S : Species) {b : ℝ}

/-- Dimensionless moment after the exponential substitution. For n bubbles
the physical prefactor is (α/π) (Nα/(3π))ⁿ. -/
def moment (n : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), curve S t ^ n * exp (-2*t)

/-- Comparison value from a translated linear ramp for positive orders. -/
def principal (n : ℕ) := exp (-2 * shift S) * ((n.factorial : ℝ) / 2^(n+1))

theorem gamma_area {w : ℝ} (hw : 0 < w) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), t^n * exp (-w*t)) = (n.factorial : ℝ)/w^(n+1) := by
  have g := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := n) one_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) hw
  rw [div_one, one_div_one, mul_one, div_one, Gamma_nat_eq_factorial, rpow_neg hw.le,
    rpow_add hw, rpow_one, Real.rpow_natCast, ← pow_succ] at g
  simpa [div_eq_mul_inv, mul_comm] using g

theorem gamma_int {w : ℝ} (hw : 0 < w) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t^n * exp (-w*t)) (Ioi 0) :=
  Integrable.of_integral_ne_zero ((gamma_area hw n).trans_ne (by positivity))

private theorem ramp_area (hb : 0 < b) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), max 0 (t-b)^(n+1) * exp (-2*t)) =
      exp (-2*b) * (((n+1).factorial : ℝ)/2^(n+1+1)) := by
  let f (t : ℝ) := max 0 (t-b)^(n+1) * exp (-2*t)
  have a (c : ℝ) (h : c ≤ b) : (∫ t in Ioi c, f t) = ∫ t, f t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)
    have p := not_lt.mp (show ¬ c < t from ht)
    simp [f, max_eq_left (sub_nonpos.mpr (p.trans h))]
  have e : (fun t => t + b) '' Ioi (0 : ℝ) = Ioi b := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact lt_add_of_pos_left b ht
    exact fun h => ⟨x-b, show 0 < x-b from sub_pos.mpr (mem_Ioi.mp h), sub_add_cancel _ _⟩
  have hd (t : ℝ) (_ : t ∈ Ioi 0) :
      HasDerivWithinAt (fun u => u+b) 1 (Ioi 0) t :=
    ((hasDerivAt_id' t).add_const b).hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    (show InjOn (fun t : ℝ => t+b) (Ioi 0) from fun _ _ _ _ => add_right_cancel) f
  rw [e] at h
  change (∫ t in Ioi 0, f t) = _
  rw [a 0 hb.le, ← a b le_rfl, h, ← gamma_area (by norm_num : (0 : ℝ) < 2),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [f, add_sub_cancel_right, max_eq_right (mem_Ioi.mp ht).le, abs_one,
    one_smul, mul_add, exp_add]
  ring

theorem moment_int (n : ℕ) :
    IntegrableOn (fun t => curve S t ^ n * exp (-2*t)) (Ioi 0) := by
  have hc := (curve_cont S).pow n
  refine (gamma_int (by norm_num : (0 : ℝ) < 2) n).mono'
    ((hc.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have q : curve S t ∈ Icc 0 t := (mean_bounds S ht).1
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg q.1 _) (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q.1 q.2 _) (exp_pos _).le

theorem moment_zero : moment S 0 = 1/2 := by
  simpa [moment] using gamma_area (by norm_num : (0 : ℝ) < 2) 0

theorem moment_upper (n : ℕ) : moment S n ≤ (n.factorial : ℝ) / 2^(n+1) := by
  rw [← gamma_area (by norm_num : (0 : ℝ) < 2)]
  refine setIntegral_mono_on (moment_int S n) (gamma_int (by norm_num) n)
    measurableSet_Ioi ?_
  intro t ht
  have q : curve S t ∈ Icc 0 t := (mean_bounds S ht).1
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q.1 q.2 _) (exp_pos _).le

/-- The exact coefficient differs from the first factorial scale by an
explicit nonnegative remainder. This bound holds at every positive order. -/
theorem moment_band (n : ℕ) :
    moment S (n+1) ∈ Icc (principal S (n+1))
      (principal S (n+1) + error S * ((n+1).factorial : ℝ) / 3^(n+1)) := by
  let f (t : ℝ) := max 0 (t - shift S) ^ (n+1) * exp (-2*t)
  have hf : (∫ t in Ioi 0, f t) = principal S (n+1) :=
    ramp_area (shift_pos S) n
  have i : IntegrableOn f (Ioi 0) :=
    Integrable.of_integral_ne_zero (hf.trans_ne (by unfold principal; positivity))
  have h : 0 ≤ error S := (error_pos S).le
  constructor
  · rw [← hf]
    apply setIntegral_mono_on i (moment_int S (n+1)) measurableSet_Ioi
    intro t ht
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_max_left _ _) (mean_bounds S ht).2.1 _) (exp_pos _).le
  have j := gamma_int (by norm_num : (0 : ℝ) < 3) n
  have e : error S * ((n+1).factorial : ℝ) / 3^(n+1) =
      error S * ((n:ℝ)+1) * (∫ t in Ioi (0 : ℝ), t^n * exp (-3*t)) := by
    rw [gamma_area (by norm_num : (0 : ℝ) < 3), Nat.factorial_succ]
    push_cast
    ring
  rw [e, ← hf, ← integral_const_mul, ← integral_add i (j.const_mul _)]
  refine setIntegral_mono_on (moment_int S _) (i.add (j.const_mul _)) measurableSet_Ioi ?_
  intro t ht
  obtain ⟨⟨l,u⟩,a,c⟩ := mean_bounds S ht
  let y := max 0 (t-shift S)
  have k : 0 ≤ y := le_max_left _ _
  have d : curve S t - y ≤ error S * exp (-t) := by
    unfold curve y
    linarith
  have p : curve S t ^ (n+1) - y ^ (n+1) ≤ error S * exp (-t) * ((n:ℝ)+1) * t^n := by
    have b := abs_pow_sub_pow_le (curve S t) y (n+1)
    rw [abs_of_nonneg (sub_nonneg.mpr (show y ≤ curve S t from a)),
      abs_of_nonneg (show 0 ≤ curve S t from l), abs_of_nonneg k,
      max_eq_left (show y ≤ curve S t from a), Nat.add_sub_cancel, Nat.cast_succ] at b
    refine (le_abs_self _).trans (b.trans ?_)
    change curve S t - y ≤ _ at d
    have v : curve S t ≤ t := u
    have w : 0 ≤ curve S t := l
    have p' : 0 ≤ curve S t - y := sub_nonneg.mpr a
    gcongr
  have v := mul_le_mul_of_nonneg_right p (exp_pos (-2*t)).le
  rw [show exp (-3*t) = exp (-t) * exp (-2*t) by rw [← exp_add]; ring_nf]
  change curve S t ^ (n+1) * _ ≤ y ^ (n+1) * _ + _
  linarith only [v]

theorem moment_pos (n : ℕ) : 0 < moment S n := by
  cases n with
  | zero => rw [moment_zero]; norm_num
  | succ n => exact lt_of_lt_of_le (by unfold principal; positivity) (moment_band S n).1

end Zitter.BubbleChain
