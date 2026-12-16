/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainExterior

/-!
# A positive transform for the static magnetic kernel

The same polynomial that normalizes each spacelike integrand gives
an explicit kernel for the entire magnetic contribution. Its sign is
fixed by the polynomial on the pair interval.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Static
open Polynomial


variable {p : ℝ[X]} {g : ℝ → ℝ} {v r b : ℝ}

private def factor (p : ℝ[X]) (v r : ℝ) :=
  (1-r) / (v + 1 / transfer r) / p.eval (-1 / transfer r)

/-- A single kernel in the inverse spectral mass variable.
At p = 1 this is the original magnetic kernel. -/
def kernel (p : ℝ[X]) (v : ℝ) :=
  p.eval v * ∫ r in Ioo (0 : ℝ) 1, factor p v r

private theorem factor_bounds (hb : 0 < b) (h : ∀ z ≤ 0, b ≤ p.eval z)
    (hv : 0 ≤ v) (hr : r ∈ Ioo (0 : ℝ) 1) :
    factor p v r ∈ Ioc 0 (1/b) := by
  have a := sub_pos.mpr hr.2
  have l := transfer_pos hr
  have z := h (-1 / transfer r) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have w := hb.trans_le z
  unfold factor
  refine ⟨by positivity,div_le_div₀ (by norm_num) ?_ hb z⟩
  refine (div_le_div_of_nonneg_left a.le (one_div_pos.mpr l)
    (le_add_of_nonneg_left hv)).trans ?_
  rw [one_div,div_inv_eq_mul,transfer,
    show (1-r) * (r^2 / (1-r)) = r^2 by field_simp]
  exact pow_le_one₀ hr.1.le hr.2.le

private theorem factor_meas (p : ℝ[X]) :
    Measurable (Function.uncurry (factor p)) := by
  unfold Function.uncurry factor transfer
  have c := p.continuous.measurable
  fun_prop

private theorem factor_positive (h : ∀ z ≤ 0, 0 < p.eval z) (hv : 0 ≤ v) :
    0 < ∫ r in Ioo (0 : ℝ) 1, factor p v r := by
  obtain ⟨b,hb,l⟩ := Cut.exterior_floor h
  have a {r : ℝ} (hr : r ∈ Ioo 0 1) := factor_bounds hb l hv hr
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ _).mpr
  · have e : Ioo (0 : ℝ) 1 ⊆ Function.support (factor p v) :=
      fun r hr => (a hr).1.ne'
    simp [inter_eq_self_of_subset_right e]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (a hr).1.le
  · have i : IntegrableOn (fun _ => 1/b) (Ioo (0 : ℝ) 1) :=
      continuous_const.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have m : Measurable (factor p v) := by
      unfold factor transfer
      have c := p.continuous.measurable
      fun_prop
    refine i.mono' m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (a hr).1.le]
    exact (a hr).2

/-- The kernel has exactly the sign of its numerator polynomial. -/
theorem sign (h : ∀ z ≤ 0, 0 < p.eval z) (hv : 0 ≤ v) (y : ℝ) :
    0 ≤ kernel p v * y ↔ 0 ≤ p.eval v * y := by
  rw [kernel,mul_right_comm]
  have t := factor_positive h hv
  exact ⟨fun a => nonneg_of_mul_nonneg_left a t,fun a => mul_nonneg a t.le⟩

private theorem joint_int (h : ∀ z ≤ 0, 0 < p.eval z) (i : IntegrableOn g (Icc 0 1)) :
    Integrable (fun a : ℝ × ℝ => factor p a.1 a.2 * (p.eval a.1 * g a.1))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  obtain ⟨b,hb,l⟩ := Cut.exterior_floor h
  have j := i.continuousOn_mul p.continuous.continuousOn isCompact_Icc
  refine ((j.norm.const_mul (1/b)).comp_fst _).mono'
    ((factor_meas p).aestronglyMeasurable.mul j.aestronglyMeasurable.comp_fst) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)] with a ha
  have m := factor_bounds hb l ha.1.1 ha.2
  rw [norm_mul,Real.norm_of_nonneg m.1.le]
  exact mul_le_mul_of_nonneg_right m.2 (norm_nonneg _)

/-- Absolute convergence justifies folding the polynomial through the
magnetic integral. This identity holds for every test density with the
specified moments, independently of any model for the spectrum. -/
theorem integrate {n : ℕ} (h : ∀ z ≤ 0, 0 < p.eval z) (d : p.natDegree ≤ n)
    (i : IntegrableOn g (Icc 0 1))
    (m : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0) :
    IntegrableOn (fun v => kernel p v * g v) (Icc 0 1) ∧
    (∫ v in Icc (0 : ℝ) 1, kernel p v * g v) =
      ∫ r in Ioo (0 : ℝ) 1, (1-r) *
        ∫ v in Icc (0 : ℝ) 1, g v / (v + 1 / transfer r) := by
  let F (a : ℝ × ℝ) := factor p a.1 a.2 * (p.eval a.1 * g a.1)
  have j := joint_int h i
  have per (v : ℝ) : kernel p v * g v = ∫ r in Ioo (0 : ℝ) 1, F (v,r) := by
    dsimp only [F]
    rw [integral_mul_const,kernel]
    ring
  refine ⟨j.integral_prod_left.congr (Eventually.of_forall fun v => (per v).symm),?_⟩
  simp_rw [per]
  rw [integral_integral_swap j]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have l := transfer_pos hr
  have w := h (-1 / transfer r) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have u (v : ℝ) : F (v,r) = (1-r) / p.eval (-1 / transfer r) *
      (p.eval v * (g v / (v + 1 / transfer r))) := by
    unfold F factor
    dsimp only
    ring
  change (∫ v in Icc (0 : ℝ) 1, F (v,r)) = _
  simp_rw [u]
  rw [integral_const_mul,Cut.at_polynomial i l m d,← mul_assoc,div_mul_cancel₀ _ w.ne']

/-- The plain static kernel gives the same answer at every degree.
This supplies the reference independent of any subtraction. -/
theorem plain (i : IntegrableOn g (Icc 0 1)) :
    IntegrableOn (fun v => kernel 1 v * g v) (Icc 0 1) ∧
    (∫ v in Icc (0 : ℝ) 1, kernel 1 v * g v) =
      ∫ r in Ioo (0 : ℝ) 1, (1-r) *
        ∫ v in Icc (0 : ℝ) 1, g v / (v + 1 / transfer r) :=
  integrate (n := 0) (by simp) (by simp) i (by simp)

/-- This folded integral is the chain contribution, including its
normalization in the anomaly. -/
theorem magnetic (S : Species) (α : ℝ) (n : ℕ) :
    α / π * (∫ v in Icc (0 : ℝ) 1, kernel 1 v * spectrum S α (n+1) v) =
      contribution S α (n+1) := by
  rw [(plain (spectral_int S α _)).2,chain_rule]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [← chain_dispersion S α (Nat.succ_pos n) (transfer_pos hr)]
  rfl

end Static

end Zitter.BubbleChain
