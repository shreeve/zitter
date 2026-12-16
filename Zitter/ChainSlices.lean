/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainEnvelope

/-!
# Removing the distinct heights from each partial fraction

The same integrable majorant works for arbitrarily small positive heights.
In particular, copies with equal physical thresholds require no limiting
argument in the masses.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {f : ℝ → ℝ} {v ε t K : ℝ} {j k : ℕ}

theorem interior_ae :
    ∀ᵐ v ∂volume.restrict (Icc (0:ℝ) 1), v ∈ Ioo (0:ℝ) 1 := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem cauchy_meas (hf : Continuous f) : Measurable (cauchy f) := by
  have h : Measurable (Function.uncurry (fun (z : ℂ) (u : ℝ) => (f u : ℂ) / (u-z))) := by
    change Measurable (fun x : ℂ × ℝ => (f x.2 : ℂ) / (x.2 - x.1))
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Icc (0:ℝ) 1))).measurable

theorem face_meas (hf : Continuous f) (c : ℝ) : Measurable (fun v => face f v c) := by
  have h : Measurable (Function.uncurry (fun (v u : ℝ) => difference f v 0 u)) := by
    change Measurable (fun x : ℝ × ℝ => difference f x.1 0 x.2)
    unfold difference
    fun_prop
  have g := (h.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Icc (0:ℝ) 1))).measurable
  unfold face
  exact g.add (by fun_prop)

/-- Auxiliary complex evaluation points for the partial fraction proof. -/
def point (t ε : ℝ) (j : ℕ) : ℂ := -(t:ℂ) + (↑((j:ℝ)*ε) : ℂ) * Complex.I

theorem separated (he : 0 < ε) (q : j ≠ k) (t : ℝ) :
    (point t ε j).im ≠ (point t ε k).im := by
  have e : (j:ℝ)*ε ≠ (k:ℝ)*ε :=
    fun r => q (by exact_mod_cast mul_right_cancel₀ he.ne' r)
  simpa [point] using e

theorem point_floor (t : ℝ) (hv : 0 ≤ v) (ε : ℝ) (k : ℕ) :
    t ≤ ‖(v:ℂ) - point t ε k‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp only [point, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
    add_zero, sub_neg_eq_add]
  exact le_trans (le_add_of_nonneg_left hv) (le_abs_self _)

theorem away (ht : 0 < t) (hv : 0 ≤ v) (ε : ℝ) (k : ℕ) : (v : ℂ) ≠ point t ε k :=
  sub_ne_zero.mp (norm_pos_iff.mp (ht.trans_le (point_floor t hv ε k)))

private theorem point_sub (t ε : ℝ) (j k : ℕ) :
    point t ε j - point t ε k = (↑(((j:ℝ)-k)*ε) : ℂ)*Complex.I := by
  unfold point
  push_cast
  ring

/-- Boundary value of the numerator at index k. -/
def rim (f : ℝ → ℝ) (s : Finset ℕ) (k : ℕ) (v : ℝ) :=
  (f v : ℂ) * ∏ j ∈ s.erase k, face f v ((j:ℝ)-k)

theorem rim_meas (hf : Continuous f) (s : Finset ℕ) (k : ℕ) : Measurable (rim f s k) :=
  (Complex.continuous_ofReal.comp hf).measurable.mul
    (Finset.measurable_prod _ fun _ _ => face_meas hf _)

variable (hf : Continuous f) (hk : 0 ≤ K)
  (b : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ K)
  (modulus : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ K * √|u - v|)

include hf hk modulus in
theorem slice_limit (hv : v ∈ Ioo (0 : ℝ) 1) (t : ℝ) (s : Finset ℕ) (k : ℕ) :
    Tendsto (fun ε => slice f (point t ε) s k v) (𝓝[>] 0) (𝓝 (rim f s k v)) := by
  simp only [slice, rim, point_sub]
  refine Tendsto.const_mul _ (tendsto_finsetProd _ fun j hj => ?_)
  have e := (Finset.mem_erase.mp hj).1
  exact face_limit hf hk modulus hv (sub_ne_zero.mpr (by exact_mod_cast e))

include hf hk b modulus in
theorem slice_bound (hv : v ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) (t : ℝ) (s : Finset ℕ) (k : ℕ) :
    ‖slice f (point t ε) s k v‖ ≤ K * envelope K v ^ (s.erase k).card := by
  simp only [slice, point_sub, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
  rw [← Finset.prod_const]
  have a := b v (Ioo_subset_Icc_self hv)
  refine mul_le_mul a (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) hk
  intro j hj
  have e := (Finset.mem_erase.mp hj).1
  exact cauchy_bound hf hk modulus hv a
    (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast e)) he.ne')

include hf hk b modulus in
theorem rim_int (s : Finset ℕ) (k : ℕ) : IntegrableOn (rim f s k) (Icc 0 1) := by
  refine ((envelope_int hk (s.erase k).card).const_mul K).mono'
    (rim_meas hf s k).aestronglyMeasurable ?_
  filter_upwards [interior_ae] with v hv
  refine le_of_tendsto (slice_limit hf hk modulus hv 1 s k).norm ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact slice_bound hf hk b modulus hv he 1 s k

end Cut

end Zitter.BubbleChain
