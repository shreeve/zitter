/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainBoundary

/-!
# Boundary products are integrable to every finite power

Only endpoint logarithms remain after the local subtraction. Their
moments reduce to ordinary gamma integrals.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


private theorem log_int (n : ℕ) : IntegrableOn (fun u => |log u|^n) (Icc 0 1) := by
  let g (t : ℝ) := exp (-t)
  have e : g '' (Ioi 0) = Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
    intro hu
    exact ⟨-log u, neg_pos.mpr (log_neg hu.1 hu.2), by simp [g, exp_log hu.1]⟩
  have a : InjOn g (Ioi 0) :=
    fun _ _ _ _ h => neg_injective (exp_injective h)
  have d (t : ℝ) (_ : t ∈ Ioi 0) : HasDerivWithinAt g (-exp (-t)) (Ioi 0) t :=
    ((hasDerivAt_id' t).neg.exp.congr_deriv (by simp)).hasDerivWithinAt
  rw [integrableOn_Icc_iff_integrableOn_Ioo, ← e,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi d a]
  refine (gamma_int zero_lt_one n).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [g, mul_neg, mul_one, log_exp, abs_neg, abs_of_pos (exp_pos _),
    abs_of_pos (show 0 < t from ht), smul_eq_mul, mul_comm]

private theorem sum_int {f g : ℝ → ℝ} {n : ℕ}
    (mf : Measurable f) (mg : Measurable g)
    (pf : ∀ v, 0 ≤ f v) (pg : ∀ v, 0 ≤ g v)
    (i : IntegrableOn (fun u => f u ^ n) (Icc 0 1))
    (j : IntegrableOn (fun u => g u ^ n) (Icc 0 1)) :
    IntegrableOn (fun u => (f u + g u)^n) (Icc 0 1) := by
  refine ((i.add j).const_mul ((2:ℝ)^n)).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun u => ?_
  simp only [Pi.add_apply, Real.norm_of_nonneg (pow_nonneg (add_nonneg (pf u) (pg u)) n)]
  rcases le_total (f u) (g u) with h|h
  · refine le_trans (pow_le_pow_left₀ (add_nonneg (pf u) (pg u))
      (show f u + g u ≤ 2*g u by linarith) n) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (pf u) n)) (by positivity)
  refine le_trans (pow_le_pow_left₀ (add_nonneg (pf u) (pg u))
    (show f u + g u ≤ 2*f u by linarith) n) ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (pg u) n)) (by positivity)

theorem envelope_int {K : ℝ} (hk : 0 ≤ K) (n : ℕ) :
    IntegrableOn (fun v => envelope K v ^ n) (Icc 0 1) := by
  have j : IntegrableOn (fun u : ℝ => |log (1-u)|^n) (Icc 0 1) := by
    have i := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (log_int n)
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    simpa using (i.comp_sub_left 1).symm
  have a := sum_int (f := fun v => |log v|) (g := fun v => |log (1-v)|)
    (by fun_prop) (by fun_prop) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    (log_int n) j
  have b := sum_int (g := fun _ => π) (by fun_prop) measurable_const
    (fun _ => by positivity) (fun _ => pi_pos.le) a (integrableOn_const (by simp))
  have p := b.const_mul (K^n)
  simp_rw [← mul_pow] at p
  exact sum_int (f := fun _ => K*4) measurable_const (by fun_prop)
    (fun _ => by positivity) (fun _ => by positivity) (integrableOn_const (by simp)) p

end Cut

end Zitter.BubbleChain
