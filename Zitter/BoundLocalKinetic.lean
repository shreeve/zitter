/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSpectral

/-!
# A local convex functional of the radial density and its slope
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Put h = m n, b = n/r and k = n' for radial probability n dr.
The dimensionless argument x is the tangent of a trial spinor angle. -/
def localPlane (h b k x : ℝ) : ℝ :=
  (h * (1 - x ^ 2) + 2 * b * x) / (1 + x ^ 2) - k * arctan x

/-- Free energy, including the rest term, after local maximization.
This is a scalar function of three real numbers. -/
def localKinetic (h b k : ℝ) : ℝ := sSup (localPlane h b k '' Icc (0 : ℝ) 1)

variable {h b k x y : ℝ}

theorem localPlane_continuous (h b k : ℝ) : Continuous (localPlane h b k) := by
  unfold localPlane
  fun_prop (disch := intro x; positivity)

theorem localKinetic_continuous :
    Continuous (fun t : ℝ × ℝ × ℝ => localKinetic t.1 t.2.1 t.2.2) := by
  apply isCompact_Icc.continuous_sSup (f := fun t : ℝ × ℝ × ℝ => localPlane t.1 t.2.1 t.2.2)
  change Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ =>
    localPlane p.1.1 p.1.2.1 p.1.2.2 p.2)
  unfold localPlane
  fun_prop (disch := intro x; positivity)

theorem localKinetic_attained (h b k : ℝ) :
    ∃ x ∈ Icc (0 : ℝ) 1, localKinetic h b k = localPlane h b k x :=
  isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.mpr zero_le_one)
    (localPlane_continuous h b k).continuousOn

theorem localPlane_le (h b k : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    localPlane h b k x ≤ localKinetic h b k :=
  le_csSup (isCompact_Icc.image (localPlane_continuous h b k)).bddAbove
    (mem_image_of_mem _ hx)

theorem localKinetic_convex (a b c d e f : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    localKinetic (u * a + v * d) (u * b + v * e) (u * c + v * f) ≤
      u * localKinetic a b c + v * localKinetic d e f := by
  obtain ⟨x, hx, j⟩ := localKinetic_attained (u * a + v * d) (u * b + v * e) (u * c + v * f)
  rw [j]
  apply le_trans (b := u * localPlane a b c x + v * localPlane d e f x)
  · exact le_of_eq (by unfold localPlane; ring)
  exact add_le_add (mul_le_mul_of_nonneg_left (localPlane_le a b c hx) hu)
    (mul_le_mul_of_nonneg_left (localPlane_le d e f hx) hv)

theorem localKinetic_range (hh : 0 ≤ h) (hb : 0 ≤ b) (k : ℝ) :
    h ≤ localKinetic h b k ∧ localKinetic h b k ≤ h + b + π / 4 * |k| := by
  refine ⟨by simpa [localPlane] using localPlane_le h b k (left_mem_Icc.mpr zero_le_one), ?_⟩
  obtain ⟨x, hx, i⟩ := localKinetic_attained h b k
  have a : (h * (1 - x ^ 2) + 2 * b * x) / (1 + x ^ 2) ≤ h + b := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hh (sq_nonneg x), mul_nonneg hb (sq_nonneg (x - 1))]
  have y : arctan x ≤ π / 4 := (arctan_mono hx.2).trans_eq arctan_one
  have u := (mul_le_mul_of_nonneg_left (neg_le_abs k) (arctan_nonneg.mpr hx.1)).trans
    (mul_le_mul_of_nonneg_right y (abs_nonneg k))
  rw [i, localPlane]
  linarith only [a, u]

end Zitter.BoundElectron
