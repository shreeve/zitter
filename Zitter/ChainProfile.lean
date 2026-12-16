/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ElectronExpansion
import Zitter.ScreenStandard

/-!
# One-loop bubbles at every momentum in the magnetic integral

Each species has the electron's charge magnitude and mass at least as
large as the external electron mass. The normalized one-loop polarization
is vpLog. No high-energy approximation is made. Write r = 1 - exp(-t).
We compare the mean of the exact polarizations with a translated ramp,
including an error bound uniform in t.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable {d r t : ℝ}

/-- Squared mass ratios dᵢ = (mₑ/Mᵢ)² for the charged species allowed in each bubble. -/
structure Species where
  count : ℕ
  nonempty : 0 < count
  d : Fin count → ℝ
  bounds : ∀ i, d i ∈ Ioc (0 : ℝ) 1

/-- In particular a massless external particle cannot be represented by zero ratios. -/
theorem ratio_exclusions (S : Species) (i : Fin S.count) :
    S.d i ≠ 0 ∧ ¬ 1 < S.d i :=
  ⟨(S.bounds i).1.ne', not_lt.mpr (S.bounds i).2⟩

/-- The electron by itself. -/
def electron : Species := ⟨1, one_pos, fun _ => 1, fun _ => ⟨one_pos, le_rfl⟩⟩

/-- A continuous change of variable from positive t to the magnetic parameter r. -/
def param (t : ℝ) := 1 - exp (-t)

theorem param_range (ht : 0 < t) : param t ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht)), sub_lt_self _ (exp_pos _)⟩

private theorem transfer_param (t : ℝ) : transfer (param t) = exp t * (param t)^2 := by
  rw [transfer, show 1-param t = exp (-t) by unfold param; ring, exp_neg, div_inv_eq_mul, mul_comm]

private theorem log_lower (hd : d ∈ Ioc (0 : ℝ) 1) (ht : 0 < t) :
    t - (5/3 - log d) ≤ vpLog (d * transfer (param t)) := by
  let f (y : ℝ) := 6 * vpPair y * log (d * exp t) + 6 * vpPair y * log (vpPair y)
  have a : Continuous (fun y => 6 * vpPair y * log (d * exp t)) := by fun_prop
  have b : Continuous (fun y => 6 * vpPair y * log (vpPair y)) := by
    simp_rw [mul_assoc]
    fun_prop
  have e : (∫ y in (0 : ℝ)..1, f y) = t - (5/3 - log d) := by
    unfold f
    rw [intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, vp_normalization, vp_log_moment,
      log_mul hd.1.ne' (exp_pos t).ne', log_exp]
    ring
  rw [← e]
  have j := mul_pos hd.1 (transfer_pos (param_range ht))
  refine intervalIntegral.integral_mono_on zero_le_one
    ((a.add b).intervalIntegrable _ _) (vp_integrable j.le).1 ?_
  intro y hy
  obtain hz | hp := (vpPair_range hy).1.eq_or_lt
  · simp [f, ← hz]
  have h : d * vpPair y ≤ 1/4 := by
    have q : vpPair y ≤ 1/4 := by unfold vpPair; nlinarith [sq_nonneg (y-1/2)]
    exact (mul_le_of_le_one_left hp.le hd.2).trans q
  have j' := mul_pos hd.1 (exp_pos t)
  have u : d * exp t * vpPair y ≤ 1 + d * transfer (param t) * vpPair y := by
    rw [transfer_param]
    have ee : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have iden : d * exp t * vpPair y - d * (exp t * param t ^ 2) * vpPair y =
        d * vpPair y * (1 + param t) := by
      calc
        _ = d * vpPair y * (1 + param t) * (exp t * exp (-t)) := by unfold param; ring
        _ = _ := by rw [ee, mul_one]
    linarith [mul_le_mul_of_nonneg_left (show 1+param t ≤ 2 by linarith [(param_range ht).2])
      (mul_pos hd.1 hp).le]
  have l := log_le_log (mul_pos j' hp) u
  rw [log_mul j'.ne' hp.ne'] at l
  unfold f
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left l (by positivity)

private theorem log_upper (hd : d ∈ Ioc (0 : ℝ) 1) (ht : 0 < t) :
    vpLog (d * transfer (param t)) ≤ t := by
  have h := param_range ht
  have m := mul_pos hd.1 (transfer_pos h)
  have a : Continuous (fun y => 6 * vpPair y) := by fun_prop
  have e : (∫ y in (0 : ℝ)..1, 6 * vpPair y * t) = t := by
    rw [intervalIntegral.integral_mul_const, vp_normalization, one_mul]
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one
    (vp_integrable m.le).1 ((a.mul continuous_const).intervalIntegrable _ _) ?_) (le_of_eq e)
  intro y hy
  have p := vpPair_range hy
  have u : 1 + d * transfer (param t) * vpPair y ≤ exp t := by
    have iden : exp t * param t = exp t - 1 := by
      unfold param
      rw [mul_sub, mul_one, ← exp_add]; simp
    have hz : transfer (param t) ≤ exp t * param t := by
      rw [transfer_param]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one h.1.le h.2.le (by decide : 2 ≠ 0))
        (exp_pos _).le
    linarith [mul_le_of_le_one_right m.le p.2,
      mul_le_of_le_one_left (transfer_pos h).le hd.2]
  have l := log_le_log (add_pos_of_pos_of_nonneg one_pos (mul_nonneg m.le p.1)) u
  rw [log_exp] at l
  exact mul_le_mul_of_nonneg_left l (mul_nonneg (by norm_num) p.1)

/-- The finite-mass logarithmic shift, with its exact coefficient of t.
The error estimate holds even where the logarithmic approximation is negative. -/
theorem profile_bounds (hd : d ∈ Ioc (0 : ℝ) 1) (ht : 0 < t) :
    let p := vpLog (d * transfer (param t))
    p ∈ Icc (0 : ℝ) t ∧
    p ∈ Icc (t - (5/3 - log d)) (t - (5/3 - log d) + 6/d * exp (-t)) := by
  have h := param_range ht
  have m := mul_pos hd.1 (transfer_pos h)
  have u := mul_pos hd.1 (exp_pos t)
  have j : d * transfer (param t) ≤ d * exp t := by
    rw [transfer_param]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ h.1.le h.2.le)) hd.1.le
  have a := vp_monotone (show (0 : ℝ) ≤ 0 by norm_num) m.le m.le
  rw [vp_at_zero.1] at a
  refine ⟨⟨a, log_upper hd ht⟩, log_lower hd ht,
    ((vp_monotone m.le u.le j).trans (vp_shift u).2).trans_eq ?_⟩
  rw [log_mul hd.1.ne' (exp_pos t).ne', log_exp, exp_neg, div_mul_eq_div_div]
  ring

variable (S : Species)

/-- The arithmetic mean of the exact one-loop polarizations. The power of the
sum, before dividing by the species count, includes every ordering of flavours. -/
def meanLog (r : ℝ) : ℝ :=
  (∑ i, vpLog (S.d i * transfer r)) / S.count

/-- Position of the asymptotic ramp in t. -/
def shift := (∑ i, (5/3 - log (S.d i))) / S.count

/-- Error coefficient for the translated ramp. -/
def error := (∑ i, 6 / S.d i) / S.count

theorem count_pos : (0 : ℝ) < S.count := by exact_mod_cast S.nonempty

theorem shift_pos : 0 < shift S := by
  have : NeZero S.count := ⟨S.nonempty.ne'⟩
  refine div_pos (Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty) (count_pos S)
  linarith [Real.log_nonpos (S.bounds i).1.le (S.bounds i).2]

theorem error_pos : 0 < error S := by
  have : NeZero S.count := ⟨S.nonempty.ne'⟩
  exact div_pos (Finset.sum_pos (fun i _ => div_pos (by norm_num) (S.bounds i).1)
    Finset.univ_nonempty) (count_pos S)

/-- Global enclosure for the exact mean, without any threshold approximation. -/
theorem mean_bounds (ht : 0 < t) :
    meanLog S (param t) ∈ Icc (0 : ℝ) t ∧
    meanLog S (param t) ∈ Icc (max 0 (t - shift S))
      (max 0 (t - shift S) + error S * exp (-t)) := by
  have p := count_pos S
  have b (i : Fin S.count) := profile_bounds (S.bounds i) ht
  have a : 0 ≤ meanLog S (param t) :=
    div_nonneg (Finset.sum_nonneg fun i _ => (b i).1.1) p.le
  have u : (∑ _i : Fin S.count, t) = S.count * t := by simp
  refine ⟨⟨a, (div_le_iff₀ p).mpr ?_⟩, max_le a ?_, ?_⟩
  · rw [mul_comm, ← u]
    exact Finset.sum_le_sum (fun i _ => (b i).1.2)
  · have l := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (b i).2.1)
    rw [Finset.sum_sub_distrib, u] at l
    unfold shift meanLog
    rw [le_div_iff₀ p, sub_mul, div_mul_cancel₀ _ p.ne', mul_comm t]
    exact l
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (b i).2.2)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, u, ← Finset.sum_mul] at h
    refine le_trans ?_ (add_le_add_left (le_max_right (0 : ℝ) (t-shift S)) _)
    unfold meanLog shift error
    refine le_trans (div_le_div_of_nonneg_right h p.le) ?_
    field_simp
    exact le_of_eq (by ring)

/-- Exponential coordinate used in the moments. -/
def curve (t : ℝ) := meanLog S (param t)

theorem curve_cont : ContinuousOn (curve S) (Ioi 0) := by
  have b : ContinuousOn param (Ioi 0) := by unfold param; fun_prop
  have f : ContinuousOn (fun t => transfer (param t)) (Ioi 0) :=
    (b.pow 2).div (continuousOn_const.sub b)
      (fun _ ht => (sub_pos.mpr (param_range ht).2).ne')
  have g (i : Fin S.count) :
      ContinuousOn (fun t => vpLog (S.d i * transfer (param t))) (Ioi 0) := by
    have c : ContinuousOn (fun t => S.d i * transfer (param t)) (Ioi 0) :=
      continuousOn_const.mul f
    exact vp_log_cont.comp c (fun _ ht =>
      (mul_pos (S.bounds i).1 (transfer_pos (param_range ht))).le)
  unfold curve meanLog
  exact (continuousOn_finsetSum _ (fun i _ => g i)).div_const _

end Zitter.BubbleChain
