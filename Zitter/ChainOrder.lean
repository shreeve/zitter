/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainJump

/-!
# A monotonicity principle for the phase on a cut

For a nonnegative density with ordered translation ratios, compare
the real parts of its Cauchy transform after dividing out the local
density. At positive height the integrals are ordinary proper integrals.
The comparison survives passage to the upper boundary.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {f : ℝ → ℝ} {K a h u v : ℝ}

private def shifted (f : ℝ → ℝ) (h v t : ℝ) :=
  f (v + t) * t / f v / (t^2+h^2)

private theorem shifted_int (hf : Continuous f) (hh : 0 < h) (v a b : ℝ) :
    IntervalIntegrable (shifted f h v) volume a b := by
  apply Continuous.intervalIntegrable
  unfold shifted
  have m : ∀ t : ℝ, t^2+h^2 ≠ 0 := fun _ => by positivity
  fun_prop (disch := exact m)

private theorem shift_formula (hf : Continuous f) (hh : 0 < h) (v : ℝ) :
    (cauchy f (v+(h:ℂ)*Complex.I)).re / f v =
      ∫ t in -v..1 - v, shifted f h v t := by
  have ic : Continuous (fun u : ℝ => (f u : ℂ) / (u - (v+(h:ℂ)*Complex.I))) :=
    (Complex.continuous_ofReal.comp hf).div (by fun_prop) (fun u => avoid_height hh.ne' u v)
  rw [cauchy,← RCLike.re_to_complex,← integral_re
    (ic.continuousOn.integrableOn_Icc (μ := volume) (a := 0) (b := 1)),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_div]
  let F (u : ℝ) := ((f u : ℂ) / (u - (v+(h:ℂ)*Complex.I))).re / f v
  have e := intervalIntegral.integral_comp_add_left (a := -v) (b := 1 - v) F v
  rw [add_neg_cancel,add_sub_cancel] at e
  refine e.symm.trans (intervalIntegral.integral_congr fun t _ => ?_)
  simp only [F, shifted, Complex.div_re, Complex.normSq_apply, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring

private theorem shift_compare (hf : Continuous f) (nonneg : ∀ w ∈ Icc (0 : ℝ) 1, 0 ≤ f w)
    (hh : 0 < h) (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (le : u ≤ v)
    (ord : ∀ t ∈ Icc (-u) (1 - v), f (v + t) * t / f v ≤ f (u + t) * t / f u) :
    (cauchy f (v+(h:ℂ)*Complex.I)).re / f v ≤
      (cauchy f (u+(h:ℂ)*Complex.I)).re / f u := by
  have i := shifted_int hf hh
  have h1 := hu.1
  have h2 := hv.2
  have p := nonneg v (Ioo_subset_Icc_self hv)
  have q := nonneg u (Ioo_subset_Icc_self hu)
  have l : (∫ t in -v..-u, shifted f h v t) ≤ 0 := by
    refine neg_nonneg.mp ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg (neg_le_neg le) fun t ht => neg_nonneg.mpr ?_
    have z := nonneg (v + t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos z (by linarith [ht.2])) p) (by positivity)
  have r : 0 ≤ ∫ t in (1 - v)..1-u, shifted f h u t := by
    refine intervalIntegral.integral_nonneg (sub_le_sub_left le 1) fun t ht => ?_
    have z := nonneg (u + t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have y : 0 < t := by linarith [ht.1]
    unfold shifted
    positivity
  have m : (∫ t in -u..1 - v, shifted f h v t) ≤ ∫ t in -u..1 - v, shifted f h u t :=
    intervalIntegral.integral_mono_on (by linarith) (i _ _ _) (i _ _ _)
      (fun t ht => div_le_div_of_nonneg_right (ord t ht) (by positivity))
  rw [shift_formula hf hh,shift_formula hf hh,
    ← intervalIntegral.integral_add_adjacent_intervals (i v (-v) (-u)) (i v (-u) (1 - v)),
    ← intervalIntegral.integral_add_adjacent_intervals (i u (-u) (1 - v)) (i u (1 - v) (1-u))]
  exact (add_le_of_nonpos_left l).trans (m.trans (le_add_of_nonneg_right r))

/-- Ordered translation ratios force a nonincreasing real part
relative to the local density along the interior of the cut. -/
theorem hilbert_order (hf : Continuous f) (hk : 0 ≤ K)
    (modulus : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ K * √|u - v|)
    (nonneg : ∀ w ∈ Icc (0 : ℝ) 1, 0 ≤ f w) (ha : a ≤ 1)
    (ord : ∀ u ∈ Ioo (0 : ℝ) a, ∀ v ∈ Ioo (0 : ℝ) a, u ≤ v →
      ∀ t ∈ Icc (-u) (1 - v), f (v + t) * t / f v ≤ f (u + t) * t / f u) :
    AntitoneOn (fun v => hilbert f v / f v) (Ioo 0 a) := by
  intro u hu v hv le
  have m : Ioo (0 : ℝ) a ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl ha
  have l (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) a) :
      Tendsto (fun h : ℝ => (cauchy f (w+(h:ℂ)*Complex.I)).re / f w)
        (𝓝[>] 0) (𝓝 (hilbert f w / f w)) := by
    simpa only [one_mul,RCLike.re_to_complex,face_re] using
      ((face_limit hf hk modulus (m hw) one_ne_zero).re.div_const (f w))
  refine le_of_tendsto_of_tendsto (l v hv) (l u hu) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact shift_compare hf nonneg hh (m hu) (m hv) le (ord u hu v hv le)

end Cut

end Zitter.BubbleChain
