/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainAccuracy

/-!
# The jump of a power on the cut

The real density constructed by the separated-point dispersion proof
is exactly the imaginary part of the upper boundary value raised to
the corresponding power, divided by pi. No hypothesis on the sign of
the real part, and no division by the density, is needed.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open scoped ComplexConjugate

variable (f : ℝ → ℝ) (v : ℝ)

/-- Real part of the upper boundary value in the subtraction convention. -/
def hilbert (v : ℝ) :=
  (∫ u in Icc (0 : ℝ) 1, (f u - f v) / (u-v)) + f v * (log (1-v) - log v)

theorem face_eq (c : ℝ) :
    face f v c = (hilbert f v : ℂ) +
      ((if 0 < c then (π:ℂ) else -π) * f v) * Complex.I := by
  have a (u : ℝ) : difference f v 0 u = (((f u-f v)/(u-v) : ℝ) : ℂ) := by
    simp [difference]
  simp only [face, a, integral_complex_ofReal, hilbert, Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem face_re : (face f v 1).re = hilbert f v := by simp [face_eq]

theorem face_im : (face f v 1).im = π * f v := by simp [face_eq]

private theorem upper {c : ℝ} (hc : 0 < c) : face f v c = face f v 1 := by
  simp [face_eq, hc]

private theorem lower {c : ℝ} (hc : c < 0) : face f v c = conj (face f v 1) := by
  simp [face_eq, hc.not_gt]

private theorem add_rim (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), rim f (Finset.range (n+1)) k v) =
      face f v 1 * (∑ k ∈ Finset.range n, rim f (Finset.range n) k v) +
        f v * (conj (face f v 1))^n := by
  rw [Finset.sum_range_succ,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have l := Finset.mem_range.mp hk
    have e : 0 < (n:ℝ) - k := sub_pos.mpr (by exact_mod_cast l)
    rw [rim, rim, Finset.range_add_one, Finset.erase_insert_of_ne l.ne',
      Finset.prod_insert (by simp), upper f v e]
    ring
  rw [rim, Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  congr 1
  rw [show conj (face f v 1) ^ n = ∏ _j ∈ Finset.range n, conj (face f v 1) by simp]
  refine Finset.prod_congr rfl fun j hj => ?_
  apply lower
  exact sub_neg.mpr (by exact_mod_cast Finset.mem_range.mp hj)

private theorem jump_id (n : ℕ) :
    (2 * (π:ℂ) * Complex.I) * (∑ k ∈ Finset.range n, rim f (Finset.range n) k v) =
      face f v 1 ^ n - conj (face f v 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (π:ℂ) * Complex.I * f v = face f v 1 - conj (face f v 1) := by
      simp [face_eq]
      ring
    rw [add_rim, pow_succ, pow_succ, mul_add, mul_left_comm, ih, ← mul_assoc _ (f v : ℂ), e]
    ring

/-- The sign and normalization of the cut for an arbitrary power. -/
theorem jump (n : ℕ) : signed f n v = (face f v 1 ^ n).im / π := by
  have a := congrArg Complex.im (jump_id f v n)
  norm_num [Complex.mul_im, Complex.mul_re, Complex.re_sum] at a
  rw [← map_pow, Complex.conj_im] at a
  rw [eq_div_iff Real.pi_ne_zero, signed]
  linarith only [a]

end Cut

end Zitter.BubbleChain
