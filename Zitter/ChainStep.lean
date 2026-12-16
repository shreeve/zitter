/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainConvex

/-!
# A step bound valid even at small orders

The polarization increases by at most h under translation by h in t.
Comparing magnetic moments against their translates avoids differentiating
a power inside an improper integral. The resulting factorial-normalized
moments never increase.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable {d t h α : ℝ} (S : Species)

private theorem transfer_form (t : ℝ) : transfer (param t) = exp t + exp (-t) - 2 := by
  rw [transfer, show 1-param t = exp (-t) by unfold param; ring, div_eq_iff (exp_pos _).ne']
  unfold param
  have a := exp_add t (-t)
  rw [add_neg_cancel, exp_zero] at a
  linarith only [a]

private theorem profile_step (hd : d ∈ Ioc (0 : ℝ) 1) (ht : 0 < t) (hh : 0 < h) :
    vpLog (d * transfer (param (t+h))) ≤ vpLog (d * transfer (param t)) + h := by
  have p := mul_pos hd.1 (transfer_pos (param_range ht))
  have q := mul_pos hd.1 (transfer_pos (param_range (add_pos ht hh)))
  have i : Continuous (fun y => 6 * vpPair y * h) := by fun_prop
  have e : (∫ y in (0 : ℝ)..1, 6 * vpPair y * h) = h := by
    rw [intervalIntegral.integral_mul_const, vp_normalization, one_mul]
  refine le_trans ?_ (congrArg (vpLog (d * transfer (param t)) + ·) e).le
  rw [vpLog, vpLog, ← intervalIntegral.integral_add (vp_integrable p.le).1
    (i.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on zero_le_one (vp_integrable q.le).1
    ((vp_integrable p.le).1.add (i.intervalIntegrable _ _))
  intro y hy
  have a := (vpPair_range hy).1
  have b : d * vpPair y ≤ 1/4 :=
    (mul_le_of_le_one_left a hd.2).trans (by unfold vpPair; nlinarith [sq_nonneg (y-1/2)])
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) a)
  conv_rhs => rw [← log_exp h, ← log_mul (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg p.le a)).ne' (exp_pos _).ne']
  apply log_le_log (add_pos_of_pos_of_nonneg one_pos (mul_nonneg q.le a))
  rw [transfer_form, transfer_form, exp_add]
  have m : exp (-(t+h)) ≤ exp (-t) * exp h := by
    rw [← exp_add, exp_le_exp]
    linarith
  linarith only [mul_le_mul_of_nonneg_left m (mul_nonneg hd.1.le a),
    mul_nonneg (sub_nonneg.mpr (one_le_exp hh.le)) (show 0 ≤ 1-2*d*vpPair y by linarith)]

theorem curve_step (ht : 0 < t) (hh : 0 < h) :
    curve S (t+h) ≤ curve S t + h := by
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => profile_step (S.bounds i) ht hh)
  rw [Finset.sum_add_distrib] at a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  unfold curve meanLog
  rw [div_le_iff₀ (count_pos S), add_mul, div_mul_cancel₀ _ (count_pos S).ne', mul_comm h]
  exact a

private theorem translated (hh : 0 < h) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), (if h < t then curve S (t-h) else 0)^(n+1) * exp (-2*t)) =
      exp (-2*h) * moment S (n+1) := by
  let f (t : ℝ) := (if h < t then curve S (t-h) else 0)^(n+1) * exp (-2*t)
  have a (c : ℝ) (hc : c ≤ h) : (∫ t in Ioi c, f t) = ∫ t, f t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)
    have p := not_lt.mp (show ¬ c < t from ht)
    simp [f, not_lt.mpr (p.trans hc)]
  have e : (fun t => t + h) '' Ioi (0 : ℝ) = Ioi h := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact lt_add_of_pos_left h ht
    exact fun q => ⟨x-h, show 0 < x-h from sub_pos.mpr (mem_Ioi.mp q), sub_add_cancel _ _⟩
  have hd (t : ℝ) (_ : t ∈ Ioi 0) :
      HasDerivWithinAt (fun u => u+h) 1 (Ioi 0) t :=
    ((hasDerivAt_id' t).add_const h).hasDerivWithinAt
  have j := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    (show InjOn (fun t : ℝ => t+h) (Ioi 0) from fun _ _ _ _ => add_right_cancel) f
  rw [e] at j
  change (∫ t in Ioi 0, f t) = _
  rw [a 0 hh.le, ← a h le_rfl, j, moment, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [f, ite_eq_left (lt_add_of_pos_left h (mem_Ioi.mp ht)), add_sub_cancel_right,
    abs_one, one_smul, mul_add, exp_add]
  ring

private theorem compare_shift (hh : 0 < h) (n : ℕ) :
    moment S (n+1) - h*((n:ℝ)+1)*moment S n ≤ exp (-2*h) * moment S (n+1) := by
  have j := translated S hh n
  have ig := Integrable.of_integral_ne_zero (j.trans_ne (mul_pos (exp_pos _) (moment_pos S _)).ne')
  have f := moment_int S (n+1)
  have g := (moment_int S n).const_mul (h*((n:ℝ)+1))
  rw [← j, moment, moment, ← integral_const_mul, ← integral_sub f g]
  refine setIntegral_mono_on (f.sub g) ig measurableSet_Ioi ?_
  intro t ht
  let y := if h < t then curve S (t-h) else 0
  have r : curve S t ∈ Icc 0 t := (mean_bounds S ht).1
  have a : 0 ≤ y ∧ curve S t ≤ y+h := by
    unfold y
    split_ifs with z
    · have u := curve_step S (sub_pos.mpr z) hh
      rw [sub_add_cancel] at u
      exact ⟨(mean_bounds S (sub_pos.mpr z)).1.1,u⟩
    exact ⟨le_rfl, by linarith [r.2]⟩
  have b : curve S t ^ (n+1) - h*((n:ℝ)+1)*curve S t^n ≤ y^(n+1) := by
    rcases le_total y (curve S t) with l | l
    · have p := abs_pow_sub_pow_le (curve S t) y (n+1)
      rw [abs_of_nonneg (sub_nonneg.mpr l), abs_of_nonneg r.1, abs_of_nonneg a.1,
        max_eq_left l, Nat.add_sub_cancel, Nat.cast_succ] at p
      have e := (le_abs_self _).trans p
      linarith only [e, mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr a.2)
        (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (pow_nonneg r.1 n))]
    exact (sub_le_self _ (mul_nonneg (by positivity) (pow_nonneg r.1 n))).trans
      (pow_le_pow_left₀ r.1 l _)
  change curve S t ^ (n+1) * _ - _ ≤ y^(n+1)*_
  linarith only [mul_le_mul_of_nonneg_right b (exp_pos (-2*t)).le]

/-- The exact upper ratio is no larger than the factorial asymptotic ratio,
even at order zero. -/
theorem moment_step (n : ℕ) :
    2 * moment S (n + 1) ≤ ((n:ℝ)+1) * moment S n := by
  let k := ((n:ℝ)+1) * moment S n
  have bound (h : ℝ) (hh : 0 < h) :
      2 * moment S (n+1) ≤ (1+2*h)*k := by
    have j := compare_shift S hh n
    have e : exp (-2*h) ≤ 1/(1+2*h) := by
      rw [neg_mul, exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (2*h)])
    have u := j.trans (mul_le_mul_of_nonneg_right e (moment_pos S _).le)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at u
    apply le_of_mul_le_mul_left _ hh
    unfold k
    linarith only [u]
  have t : Tendsto (fun h : ℝ => (1+2*h)*k) (𝓝[>] 0) (𝓝 ((1+2*0)*k)) :=
    (by fun_prop : Continuous (fun h : ℝ => (1+2*h)*k)).continuousWithinAt
  rw [mul_zero, add_zero, one_mul] at t
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact bound h hh

theorem ratio_upper (hα : 0 < α) (n : ℕ) :
    ratio S α n ≤ S.count * α / (6*π) * ((n:ℝ)+1) := by
  have p := moment_pos S n
  have e := count_pos S
  have a : moment S (n+1) / moment S n ≤ ((n:ℝ)+1)/2 := by
    rw [div_le_iff₀ p]
    linarith [moment_step S n]
  exact (mul_le_mul_of_nonneg_left a
    (by positivity : 0 ≤ S.count * α / (3*π))).trans_eq (by ring)

end Zitter.BubbleChain
