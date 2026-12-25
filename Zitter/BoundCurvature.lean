/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDensitySource
import Zitter.BoundMassConvex

/-!
# Curvature of the local variational expression on the physical angle interval
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Scalar fraction in the ratio coordinate. -/
def scalarPart (x : ℝ) := (1 - x ^ 2) / (1 + x ^ 2)

/-- Coefficient of the squared error in the mean scalar fraction. -/
def curvature (m z : ℝ) := m * root z / (2 * z ^ 2)

variable {m z d h b k x y C : ℝ}

theorem curvature_pos (hm : 0 < m) (hz : 0 < z) (hu : z < 1) : 0 < curvature m z := by
  have := root_pos hz hu
  unfold curvature
  positivity

theorem scalarPart_bounds (hz : 0 < z) (hu : z < 1) (hx : x ∈ Icc 0 (ratio z)) :
    root z ≤ scalarPart x ∧ scalarPart x ≤ 1 ∧ 2 * x / (1 + x ^ 2) ≤ z := by
  have h := component_bounds (P := fun _ => 1) (Q := fun _ => x) (r := 1) hz hu one_pos
    hx.1 (by simpa using hx.2)
  simp only [density, balance, one_pow, mul_one] at h
  rw [scalarPart, le_div_iff₀ (by positivity), div_le_one (by positivity),
    div_le_iff₀ (by positivity)]
  exact ⟨h.2.2.1, by linarith [sq_nonneg x], h.2.1⟩

theorem scalarPart_deriv (x : ℝ) :
    HasDerivAt scalarPart (-4 * x / (1 + x ^ 2) ^ 2) x := by
  have d := (hasDerivAt_id' x).pow 2
  refine ((d.const_sub 1).div (d.const_add 1) (by dsimp; positivity)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Across all allowed angles, even at a charge arbitrarily close to one,
the gain from changing the scalar fraction is controlled by the rest term. -/
theorem curvature_bound (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (hx : x ∈ Icc 0 (ratio z)) (hy : y ∈ Icc 0 (ratio z)) :
    2 * curvature m z * (2 * x / (1 + x ^ 2)) * (x + y) ≤ m * (1 - x * y) := by
  have i := (scalarPart_bounds hz hu hx).2.2
  have p := hx.1
  have q := hy.1
  have c := curvature_pos hm hz hu
  have a := mul_le_mul i (add_le_add hx.2 hy.2) (add_nonneg p q) hz.le
  calc
    _ ≤ 2 * curvature m z * (z * (ratio z + ratio z)) := by
      rw [mul_assoc (2 * curvature m z)]
      exact mul_le_mul_of_nonneg_left a (by positivity)
    _ = m * (1 - ratio z ^ 2) := by
      rw [← ratio_balance hz hu, curvature]
      field_simp
      linear_combination -root z * ratio_double hz hu
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (by rw [sq]; exact mul_le_mul hx.2 hy.2 q (ratio_pos hz).le) _) hm.le

private def curved (h b k C y x : ℝ) :=
  localPlane h b k x + C * (scalarPart x - scalarPart y) ^ 2

def angleResidual (h b k y : ℝ) :=
  (2 * b * (1 - y ^ 2) - 4 * h * y) / (1 + y ^ 2) - k

private def restored (h b C y x : ℝ) :=
  4 * (b * (x + y) + h * (1 - x * y) - 2 * C * (2 * x / (1 + x ^ 2)) * (x + y)) /
    ((1 + x ^ 2) ^ 2 * (1 + y ^ 2))

private theorem curved_deriv (h b k C y x : ℝ) :
    HasDerivAt (curved h b k C y)
      (angleResidual h b k y / (1 + x ^ 2) + restored h b C y x * (y - x)) x := by
  refine ((plane_deriv h b k x).add
    ((((scalarPart_deriv x).sub_const (scalarPart y)).pow 2).const_mul C)).congr_deriv ?_
  simp only [planeSlope, angleResidual, restored, scalarPart, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp
  ring

/-- The slope conditions include the two endpoints of the admissible angle
interval. They coincide in the interior. -/
def SlopeChoice (z h b k y : ℝ) : Prop :=
  y ∈ Icc 0 (ratio z) ∧ (0 < y → 0 ≤ angleResidual h b k y) ∧
    (y < ratio z → angleResidual h b k y ≤ 0)

/-- Quadratic error control for the scalar fraction, uniform in radius. -/
theorem curvature_loss (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hy : SlopeChoice z (m * d) b k y) (hx : x ∈ Icc 0 (ratio z)) :
    localPlane (m * d) b k x + curvature m z * d * (scalarPart x - scalarPart y) ^ 2 ≤
      localPlane (m * d) b k y := by
  let F := curved (m * d) b k (curvature m z * d) y
  have i (s : ℝ) (hs : s ∈ Icc 0 (ratio z)) :
      0 ≤ restored (m * d) b (curvature m z * d) y s := by
    unfold restored
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by norm_num)
    linarith only [mul_nonneg hb (add_nonneg hs.1 hy.1.1),
      mul_le_mul_of_nonneg_right (curvature_bound hm hz hu hs hy.1) hd]
  have c : Continuous F := continuous_iff_continuousAt.mpr
    (fun s => (curved_deriv _ _ _ _ _ s).continuousAt)
  have g : F y = localPlane (m * d) b k y := by simp [F, curved]
  refine le_trans (b := F y) ?_ g.le
  rcases le_total x y with j|j
  · have a : MonotoneOn F (Icc 0 y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) c.continuousOn
        (fun s _ => (curved_deriv (m * d) b k (curvature m z * d) y s).hasDerivWithinAt)
      intro s hs
      rw [interior_Icc] at hs
      exact add_nonneg (div_nonneg (hy.2.1 (hs.1.trans hs.2)) (by positivity))
        (mul_nonneg (i s ⟨hs.1.le, hs.2.le.trans hy.1.2⟩) (sub_nonneg.mpr hs.2.le))
    exact a ⟨hx.1, j⟩ (right_mem_Icc.mpr hy.1.1) j
  have a : AntitoneOn F (Icc y (ratio z)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) c.continuousOn
      (fun s _ => (curved_deriv (m * d) b k (curvature m z * d) y s).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    exact add_nonpos (div_nonpos_of_nonpos_of_nonneg (hy.2.2 (hs.1.trans hs.2)) (by positivity))
      (mul_nonpos_of_nonneg_of_nonpos (i s ⟨hy.1.1.trans hs.1.le, hs.2.le⟩)
        (sub_nonpos.mpr hs.1.le))
  exact a (left_mem_Icc.mpr hy.1.2) ⟨j, hx.2⟩ j

end Zitter.BoundElectron
