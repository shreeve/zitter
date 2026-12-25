/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLocalKinetic

/-!
# The maximizing angle is selected by the slope of the density
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {h b k x y : ℝ}

def planeSlope (h b k x : ℝ) :=
  (2 * b * (1 - x ^ 2) - 4 * h * x - k * (1 + x ^ 2)) / (1 + x ^ 2) ^ 2

theorem plane_deriv (h b k x : ℝ) :
    HasDerivAt (localPlane h b k) (planeSlope h b k x) x := by
  have u := (hasDerivAt_id' x).pow 2
  have d := ((u.const_sub 1).const_mul h).add ((hasDerivAt_id' x).const_mul (2 * b))
  refine ((d.div (u.const_add 1) (by dsimp; positivity)).sub
    ((hasDerivAt_arctan x).const_mul k)).congr_deriv ?_
  simp only [planeSlope, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem localKinetic_match (hh : 0 ≤ h) (hb : 0 ≤ b) (hy : y ∈ Icc (0 : ℝ) 1)
    (e : k * (1 + y ^ 2) = 2 * b * (1 - y ^ 2) - 4 * h * y) :
    localKinetic h b k = localPlane h b k y := by
  have d (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ∃ a, 0 ≤ a ∧ planeSlope h b k x = a * (y - x) := by
    refine ⟨4 * (b * (x + y) + h * (1 - x * y)) / ((1 + x ^ 2) ^ 2 * (1 + y ^ 2)), ?_, ?_⟩
    · have j := sub_nonneg.mpr ((mul_le_of_le_one_left hy.1 hx.2).trans hy.2)
      have := hx.1
      have := hy.1
      positivity
    unfold planeSlope
    field_simp
    linear_combination -(1 + x ^ 2) * e
  obtain ⟨x, hx, hx'⟩ := localKinetic_attained h b k
  refine le_antisymm (hx'.le.trans ?_) (localPlane_le h b k hy)
  rcases le_total x y with i|i
  · have u : MonotoneOn (localPlane h b k) (Icc 0 y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (localPlane_continuous _ _ _).continuousOn
        (fun x _ => (plane_deriv h b k x).hasDerivWithinAt)
      intro s hs
      have l := interior_subset hs
      obtain ⟨a, p, u⟩ := d _ ⟨l.1, l.2.trans hy.2⟩
      rw [u]
      exact mul_nonneg p (sub_nonneg.mpr l.2)
    exact u ⟨hx.1, i⟩ (right_mem_Icc.mpr hy.1) i
  have u : AntitoneOn (localPlane h b k) (Icc y 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (localPlane_continuous _ _ _).continuousOn
      (fun x _ => (plane_deriv h b k x).hasDerivWithinAt)
    intro s hs
    have l := interior_subset hs
    obtain ⟨a, p, u⟩ := d _ ⟨hy.1.trans l.1, l.2⟩
    rw [u]
    exact mul_nonpos_of_nonneg_of_nonpos p (sub_nonpos.mpr l.1)
  exact u (left_mem_Icc.mpr hy.2) ⟨i, hx.2⟩ i

/-- At an interior maximizer the slope condition is necessary without any
assumption on the input triple. -/
theorem localKinetic_stationary (hy : y ∈ Ioo (0 : ℝ) 1)
    (u : localKinetic h b k = localPlane h b k y) :
    k * (1 + y ^ 2) = 2 * b * (1 - y ^ 2) - 4 * h * y := by
  have p : IsLocalMax (localPlane h b k) y := by
    filter_upwards [Icc_mem_nhds hy.1 hy.2] with x hx using (localPlane_le h b k hx).trans_eq u
  have v := p.hasDerivAt_eq_zero (plane_deriv h b k y)
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp v).resolve_right (by positivity))).symm

end Zitter.BoundElectron
