/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainIntegral

/-!
# Boundary values for the constant Cauchy density

Integrate first for a nonzero imaginary part. An elementary real primitive
gives both the logarithm and the jump at the cut.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {v h : ℝ}

/-- Unit-interval Cauchy kernel at height h, used for the constant part of
the subtracted density. The singular limit is taken after integration. -/
def edge (v h : ℝ) := ∫ u in Icc (0 : ℝ) 1, ((u : ℂ) - (v+h*Complex.I))⁻¹

theorem avoid_height (hh : h ≠ 0) (u v : ℝ) : (u : ℂ) - (v+h*Complex.I) ≠ 0 := by
  intro q
  exact hh (by simpa using congrArg Complex.im q)

theorem edge_int (hh : h ≠ 0) (v : ℝ) :
    Continuous (fun u : ℝ => ((u : ℂ) - (v+h*Complex.I))⁻¹) :=
  (Complex.continuous_ofReal.sub continuous_const).inv₀ (fun u => avoid_height hh u v)

private def primitive (v h u : ℝ) : ℂ :=
  ((log ((u-v)^2+h^2) / 2 : ℝ) : ℂ) + arctan ((u-v)/h) * Complex.I

private theorem primitive_deriv (hh : h ≠ 0) (u v : ℝ) :
    HasDerivAt (primitive v h) ((u : ℂ) - (v+h*Complex.I))⁻¹ u := by
  have p : 0 < (u-v)^2+h^2 := by positivity
  have t := (hasDerivAt_id' u).sub_const v
  have a := (((t.fun_pow 2).add_const (h^2)).log p.ne').div_const 2
  have b := ((t.div_const h).arctan.ofReal_comp).mul_const Complex.I
  refine (a.ofReal_comp.add b).congr_deriv ?_
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.I_re, Complex.I_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one, mul_zero, add_zero,
      sub_zero, zero_sub, neg_neg, ← sq, neg_sq, zero_add, zero_pow (by decide : 2 ≠ 0)] <;>
    field_simp
  ring

/-- Evaluate the Cauchy transform of 1, keeping both boundary values. -/
theorem edge_formula (hh : h ≠ 0) (v : ℝ) :
    edge v h =
      (((log ((1-v)^2+h^2)-log (v^2+h^2)) / 2 : ℝ) : ℂ) +
      (arctan ((1-v)/h)+arctan (v/h)) * Complex.I := by
  rw [edge, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => primitive_deriv hh u v) ((edge_int hh v).intervalIntegrable _ _)]
  simp only [primitive, zero_sub, neg_sq, neg_div, arctan_neg]
  push_cast
  ring

private theorem log_bound {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (h : ℝ) : log (u^2+h^2) - log (v^2+h^2) ≤ -2 * log v := by
  have u2 := pow_le_one₀ hu.1.le hu.2.le (n := 2)
  have v2 := pow_le_one₀ hv.1.le hv.2.le (n := 2)
  have p := hu.1
  have q := hv.1
  have e : (u^2+h^2)*v^2 ≤ v^2+h^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right u2 (sq_nonneg v),
      mul_le_mul_of_nonneg_left v2 (sq_nonneg h)]
  have k := log_le_log (by positivity) e
  rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at k
  linarith

theorem edge_bound (hv : v ∈ Ioo (0 : ℝ) 1) (hh : h ≠ 0) :
    ‖edge v h‖ ≤ |log v| + |log (1-v)| + π := by
  have q : 1-v ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hv.2, sub_lt_self _ hv.1⟩
  have l := log_bound q hv h
  have r := log_bound hv q h
  have w (x : ℝ) : |arctan x| ≤ π / 2 :=
    abs_le.mpr ⟨(neg_pi_div_two_lt_arctan x).le, (arctan_lt_pi_div_two x).le⟩
  rw [edge_formula hh]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  apply add_le_add
  · rw [abs_le]
    constructor <;> linarith [neg_le_abs (log v),neg_le_abs (log (1-v)),
      abs_nonneg (log v),abs_nonneg (log (1-v))]
  exact le_trans (abs_add_le ..) (by linarith only [w ((1-v)/h), w (v/h)])

variable {c : ℝ}

private theorem atan_pos (hv : 0 < v) (hc : 0 < c) :
    Tendsto (fun ε : ℝ => arctan (v/(c*ε))) (𝓝[>] 0) (𝓝 (π/2)) := by
  have e := tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hv hc)
  refine (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp e).congr ?_
  intro ε
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv]
  ring_nf

private theorem atan_limit (hv : 0 < v) (hc : c ≠ 0) :
    Tendsto (fun ε : ℝ => arctan (v/(c*ε))) (𝓝[>] 0)
      (𝓝 (if 0 < c then π/2 else -(π/2))) := by
  rcases hc.lt_or_gt with l | p
  · rw [ite_eq_right l.not_gt]
    simpa [neg_mul,div_neg] using (atan_pos hv (neg_pos.mpr l)).neg
  rw [ite_eq_left p]
  exact atan_pos hv p

/-- The imaginary term has opposite signs on the two sides. -/
theorem edge_limit (hv : v ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0) :
    Tendsto (fun ε => edge v (c*ε)) (𝓝[>] 0)
      (𝓝 (((log (1-v) - log v : ℝ) : ℂ) + (if 0 < c then (π:ℂ) else -π)*Complex.I)) := by
  have e : Tendsto (fun ε : ℝ => (c*ε)^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h.const_mul c).pow 2
  have l := (e.const_add ((1-v)^2)).log (by rw [add_zero]; exact (sq_pos_of_pos
    (sub_pos.mpr hv.2)).ne')
  have r := (e.const_add (v^2)).log (by rw [add_zero]; exact (sq_pos_of_pos hv.1).ne')
  have a := ((l.sub r).div_const 2).ofReal
  have b := ((atan_limit (sub_pos.mpr hv.2) hc).add (atan_limit hv.1 hc)).ofReal
  have j := a.add (b.mul_const Complex.I)
  simp only [add_zero, log_pow, Nat.cast_ofNat] at j
  have y : (↑((2 * log (1-v) - 2 * log v)/2 : ℝ) : ℂ) +
      (↑((if 0 < c then π / 2 else -(π / 2)) +
        if 0 < c then π / 2 else -(π / 2) : ℝ) : ℂ) * Complex.I =
      (↑(log (1-v) - log v : ℝ) : ℂ) + (if 0 < c then (π:ℂ) else -π)*Complex.I := by
    split <;> push_cast <;> ring
  rw [y] at j
  refine j.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [edge_formula (mul_ne_zero hc (show 0 < ε from hε).ne')]
  rw [Complex.ofReal_add]

end Cut

end Zitter.BubbleChain
