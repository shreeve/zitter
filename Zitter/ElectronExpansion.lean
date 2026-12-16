/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ElectronSeries
import Zitter.ScreenPolarization

/-!
# One-loop polarization on the magnetic integration path

For 0 < r < 1 and v in [0,1] the argument of the logarithm factors as
(1-r*v)(1-r*(1-v))/(1-r). Reflection and the logarithm power series
give a positive expansion on the entire open integration interval.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Real Set MeasureTheory MassScale

variable {r v : ℝ}

/-- Dimensionless spacelike momentum in the magnetic-moment kernel. -/
def transfer (r : ℝ) := r^2/(1-r)

theorem transfer_pos (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < transfer r :=
  div_pos (sq_pos_of_pos hr.1) (sub_pos.mpr hr.2)

private def part (r v : ℝ) := 6 * vpPair v * (-log (1-r*v))

private theorem product_range (hr : r ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Icc 0 1) :
    r*v ∈ Ico (0 : ℝ) 1 :=
  ⟨mul_nonneg hr.1.le hv.1, (mul_le_of_le_one_right hr.1.le hv.2).trans_lt hr.2⟩

private theorem factor (hr : r ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Icc 0 1) :
    6*vpPair v * log (1+transfer r*vpPair v) =
      6*vpPair v * (-log (1-r)) - (part r v + part r (1-v)) := by
  have a := sub_pos.mpr (product_range hr hv).2
  have b := sub_pos.mpr (product_range hr (v := 1-v)
    ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩).2
  have h := sub_pos.mpr hr.2
  have e : 1 + transfer r * vpPair v = (1-r*v)*(1-r*(1-v))/(1-r) := by
    unfold transfer vpPair
    field_simp
    ring
  rw [e, log_div (mul_pos a b).ne' h.ne', log_mul a.ne' b.ne']
  unfold part vpPair
  ring

private theorem reflected (hr : r ∈ Ioo (0 : ℝ) 1) :
    vpLog (transfer r) = -log (1-r) - 2*(∫ v : ℝ in 0..1, part r v) := by
  have cp : ContinuousOn (part r) (Icc 0 1) := by
    have p : ContinuousOn (fun v : ℝ => 6*vpPair v) (Icc 0 1) := by fun_prop
    have q : ContinuousOn (fun v : ℝ => 1-r*v) (Icc 0 1) := by fun_prop
    exact p.mul (q.log (fun _ hv => (sub_pos.mpr (product_range hr hv).2).ne')).neg
  have i := cp.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have j : IntervalIntegrable (fun v => part r (1-v)) volume 0 1 :=
    (cp.comp (by fun_prop : ContinuousOn (fun v : ℝ => 1-v) (Icc 0 1))
    (fun _ hv => ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩)).intervalIntegrable_of_Icc zero_le_one
  have k := (by fun_prop : Continuous (fun v : ℝ =>
    6*vpPair v * (-log (1-r)))).intervalIntegrable 0 1 (μ := volume)
  have e : vpLog (transfer r) = ∫ v : ℝ in 0..1,
      6*vpPair v * (-log (1-r)) - (part r v + part r (1-v)) :=
    intervalIntegral.integral_congr (fun _ hv => factor hr
      (by rwa [uIcc_of_le zero_le_one] at hv))
  rw [e, intervalIntegral.integral_sub k (i.add j), intervalIntegral.integral_add i j,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
    intervalIntegral.integral_mul_const, vp_normalization]
  ring

theorem beta (n : ℕ) :
    (∫ v : ℝ in 0..1, v^n*(1-v)) = 1/(((n : ℝ)+1)*(n+2)) := by
  have e (v : ℝ) : v^n*(1-v) = v^n - v^(n+1) := by rw [pow_succ]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun v : ℝ => v^n)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun v : ℝ => v^(n+1))).intervalIntegrable _ _),
    integral_pow, integral_pow]
  simp only [one_pow, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ)+1+1 = n+2 by ring]
  field_simp
  ring

private def partialTerm (r : ℝ) (n : ℕ) (v : ℝ) :=
  6*vpPair v * ((r*v)^(n+1)/((n : ℝ)+1))

private theorem partial_area (r : ℝ) (n : ℕ) :
    (∫ v : ℝ in 0..1, partialTerm r n v) =
      6 * (r^(n+1)/((n : ℝ)+1)) * (1/(((n : ℝ)+3)*(n+4))) := by
  have e (v : ℝ) : partialTerm r n v = 6 * (r^(n+1)/((n : ℝ)+1)) * (v^(n+2)*(1-v)) := by
    unfold partialTerm vpPair
    rw [mul_pow, pow_succ v (n+1)]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, beta]
  push_cast
  ring

private theorem log_terms (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => 6 * (r^(n+1)/((n : ℝ)+1)) * (1/(((n : ℝ)+3)*(n+4))))
      (∫ v : ℝ in 0..1, part r v) := by
  have h := (hasSum_pow_div_log_of_abs_lt_one
    (show |r| < 1 by rw [abs_of_pos hr.1]; exact hr.2)).mul_left 6
  simp_rw [← partial_area]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := partialTerm r) (fun n _ => 6*(r^(n+1)/((n : ℝ)+1)))
    (fun n => (show Continuous (partialTerm r n) by
      unfold partialTerm; fun_prop).aestronglyMeasurable)
    ?_ (ae_of_all _ (fun _ _ => h.summable)) (intervalIntegrable_const) ?_
  · intro n
    filter_upwards with v hv
    rw [uIoc_of_le zero_le_one] at hv
    have pv := Ioc_subset_Icc_self hv
    have rv := product_range hr pv
    have w := vpPair_range pv
    unfold partialTerm
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) w.1)
      (div_nonneg (pow_nonneg rv.1 _) (by positivity)))]
    exact mul_le_mul (by linarith [w.2])
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ rv.1
        (mul_le_of_le_one_right hr.1.le hv.2) _) (by positivity))
      (div_nonneg (pow_nonneg rv.1 _) (by positivity)) (by norm_num)
  · filter_upwards with v hv
    rw [uIoc_of_le zero_le_one] at hv
    have rv := product_range hr (Ioc_subset_Icc_self hv)
    exact (hasSum_pow_div_log_of_abs_lt_one
      (show |r*v| < 1 by rw [abs_of_nonneg rv.1]; exact rv.2)).mul_left _

/-- Positive series on the entire magnetic integration path. -/
theorem polarization_series (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => coeff n * r^(n+1)) (vpLog (transfer r)) := by
  have h := hasSum_pow_div_log_of_abs_lt_one
    (show |r| < 1 by rw [abs_of_pos hr.1]; exact hr.2)
  rw [reflected hr]
  refine (h.sub ((log_terms hr).mul_left 2)).congr_fun ?_
  intro n
  unfold coeff
  ring

end Zitter.ElectronLoop
