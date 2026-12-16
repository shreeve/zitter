/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainResolvent
import Zitter.ChainSqrt

/-!
# The two boundary values of a massive Cauchy transform

The only regularity used here is a square-root modulus of continuity.
Subtract the value at the point on the cut and integrate the remaining
singularity absolutely. The bound is independent of the height.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {f : ℝ → ℝ} {v u h K c : ℝ}

/-- Difference quotient with the density at v subtracted before integration. -/
def difference (f : ℝ → ℝ) (v h u : ℝ) :=
  ((f u : ℂ) - f v) / (u - (v+h*Complex.I))

private theorem difference_bound (hk : 0 ≤ K) (hu : |f u - f v| ≤ K * √|u - v|) (h : ℝ) :
    ‖difference f v h u‖ ≤ K * (√|u - v|)⁻¹ := by
  by_cases he : u = v
  · simp [he, difference]
  have p := abs_pos.mpr (sub_ne_zero.mpr he)
  have z : |u-v| ≤ ‖(u:ℂ) - (v+h*Complex.I)‖ := by
    simpa using Complex.abs_re_le_norm ((u:ℂ) - (v+h*Complex.I))
  rw [difference, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans (div_le_div₀ (by positivity) hu p z) ?_
  nth_rw 2 [← sq_sqrt p.le]
  have t := Real.sqrt_pos.mpr p
  exact le_of_eq (by field_simp)

private theorem measurable_difference (hf : Continuous f) (v h : ℝ) :
    Measurable (difference f v h) := by unfold difference; fun_prop

variable (hf : Continuous f) (hk : 0 ≤ K)
  (modulus : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ K * √|u - v|)

include hf hk modulus in
private theorem difference_int (hv : v ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    IntegrableOn (difference f v h) (Icc 0 1) ∧
    ‖∫ u in Icc (0 : ℝ) 1, difference f v h u‖ ≤ K * 4 := by
  have d := (root_bound hv).1.const_mul K
  have e : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) 1), ‖difference f v h u‖ ≤ K * (√|u - v|)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact difference_bound hk (modulus u hu v hv) h
  refine ⟨d.mono' (measurable_difference hf v h).aestronglyMeasurable e,
    le_trans (norm_integral_le_of_norm_le d e) ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (root_bound hv).2 hk

include hf hk modulus in
private theorem difference_limit (hv : v ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    Tendsto (fun ε => ∫ u in Icc (0 : ℝ) 1, difference f v (c*ε) u) (𝓝[>] 0)
      (𝓝 (∫ u in Icc (0 : ℝ) 1, difference f v 0 u)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => K * (√|u - v|)⁻¹) (Eventually.of_forall fun _ =>
      (measurable_difference hf _ _).aestronglyMeasurable) ?_
    ((root_bound hv).1.const_mul K) ?_
  · refine Eventually.of_forall fun ε => ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact difference_bound hk (modulus u hu v hv) (c*ε)
  refine Eventually.of_forall fun u => ?_
  by_cases m : u = v
  · simp [difference, m]
  have q : ContinuousAt (fun ε : ℝ => difference f v (c*ε) u) 0 := by
    unfold difference
    have w : Continuous (fun ε : ℝ => (u:ℂ) - (v + (↑(c*ε) : ℂ)*Complex.I)) := by fun_prop
    have ne : (u:ℂ) - (v + (↑(c*(0:ℝ)) : ℂ)*Complex.I) ≠ 0 := by
      simpa using sub_ne_zero.mpr (show (u:ℂ) ≠ v by exact_mod_cast m)
    have d : ContinuousAt (fun _ : ℝ => (f u : ℂ) - f v) 0 := continuousAt_const
    exact d.div w.continuousAt ne
  simpa only [mul_zero] using q.tendsto.mono_left (nhdsWithin_le_nhds :
    𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))

include hf hk modulus in
private theorem subtract_value (hv : v ∈ Icc (0 : ℝ) 1) (hh : h ≠ 0) :
    cauchy f (v+h*Complex.I) =
      (∫ u in Icc (0 : ℝ) 1, difference f v h u) + f v * edge v h := by
  have i := (difference_int hf hk modulus hv h).1
  have j := (edge_int hh v).continuousOn.integrableOn_Icc (μ := volume) (a := 0) (b := 1)
  rw [cauchy, edge, ← integral_const_mul, ← integral_add i (j.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
  rw [difference, div_eq_mul_inv, div_eq_mul_inv, sub_mul, sub_add_cancel]

/-- Boundary value at v inside the cut, approached with velocity c ≠ 0.
Only the sign of c survives. -/
def face (f : ℝ → ℝ) (v c : ℝ) :=
  (∫ u in Icc (0 : ℝ) 1, difference f v 0 u) +
    (f v : ℂ) * (((log (1-v) - log v : ℝ) : ℂ) +
      (if 0 < c then (π:ℂ) else -π)*Complex.I)

include hf hk modulus in
theorem face_limit (hv : v ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0) :
    Tendsto (fun ε : ℝ => cauchy f (v+(↑(c*ε) : ℂ)*Complex.I)) (𝓝[>] 0) (𝓝 (face f v c)) := by
  have a := difference_limit hf hk modulus (Ioo_subset_Icc_self hv) c
  refine (a.add ((edge_limit hv hc).const_mul (f v : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (subtract_value hf hk modulus (Ioo_subset_Icc_self hv)
    (mul_ne_zero hc (show 0 < ε from hε).ne')).symm

/-- Height-independent majorant used uniformly for all shifted copies. -/
def envelope (K v : ℝ) := K * 4 + K * (|log v| + |log (1-v)| + π)

include hf hk modulus in
theorem cauchy_bound (hv : v ∈ Ioo (0 : ℝ) 1) (b : |f v| ≤ K) (hh : h ≠ 0) :
    ‖cauchy f (v+h*Complex.I)‖ ≤ envelope K v := by
  rw [subtract_value hf hk modulus (Ioo_subset_Icc_self hv) hh]
  refine le_trans (norm_add_le _ _) (add_le_add
    (difference_int hf hk modulus (Ioo_subset_Icc_self hv) _).2 ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul b (edge_bound hv hh) (norm_nonneg _) hk

end Cut

end Zitter.BubbleChain
