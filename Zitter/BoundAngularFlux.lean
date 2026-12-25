/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelOrigin

/-!
# Ground-state square completion in every angular sector
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z k E r c u : ℝ} {V P Q : ℝ → ℝ} {a : Orbital}

/-- At negative k use the reference ratio unchanged. At positive k subtract
(k+1) divided by the angular scale from the reference ratio. -/
def angularFlux (m : ℝ) (a : Orbital) (V P Q : ℝ → ℝ) (c r : ℝ) :=
  P r * Q r - a.Q r / a.P r * P r ^ 2 + c * (P r ^ 2 / angularScale m a.E V r)

def barrierCost (k c y r T u : ℝ) :=
  2 * (c - k - 1) * y / r + c * (2 * k - c) / (r * T) + c * u / T ^ 2

private theorem flux_calculation (m E A v y p q k c u T r : ℝ) (hr : 0 < r)
    (ht : 0 < T) (et : T = (m + A - v) * r) :
    let p' := -k * p / r - (m + E - v) * q
    let q' := (E - m - v) * p + k * q / r
    let y' := A - m - v - 2 / r * y + (m + A - v) * y ^ 2
    p' * q + p * q' - (y' * p ^ 2 + y * (2 * p * p')) +
      c * ((2 * p * p' * T - p ^ 2 * u) / T ^ 2) =
      (E - A) * (1 + (y - c / T) ^ 2) * p ^ 2 -
      (m + E - v) * (q - (y - c / T) * p) ^ 2 - barrierCost k c y r T u * p ^ 2 := by
  dsimp only [barrierCost]
  field_simp
  linear_combination -(c ^ 2 * p ^ 2 - 2 * c * y * p ^ 2 * T) * et

theorem Channel.angular_flux (h : Channel k m E V P Q) (f : Fits m z V a) (c : ℝ)
    (hr : 0 < r) (d : HasDerivWithinAt (angularScale m a.E V) u (Ici r) r) :
    let y := a.Q r / a.P r
    let T := angularScale m a.E V r
    HasDerivWithinAt (angularFlux m a V P Q c)
      ((E - a.E) * (1 + (y - c / T) ^ 2) * P r ^ 2 -
      (m + E - V r) * (Q r - (y - c / T) * P r) ^ 2 -
      barrierCost k c y r T u * P r ^ 2) (Ici r) r := by
  have i := f.scale_pos hr
  have b := (h.upper r hr).pow 2
  have j := ((h.upper r hr).mul (h.lower r hr)).sub
    ((f.radial.ratio_deriv hr (f.pos r hr)).mul b)
  refine (j.hasDerivWithinAt.add
    ((b.hasDerivWithinAt.div d i.ne').const_mul c)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  exact flux_calculation _ _ _ _ _ _ _ _ _ _ _ _ hr i (angularScale_eq _ _ _ _)

theorem Fits.angular_limits (f : Fits m z V a) (h : Channel k m E V P Q)
    (b : Regular P Q) (e : -m < E) (l : E ≤ a.E) (i : c = 0 ∨ 1 ≤ k) :
    Tendsto (angularFlux m a V P Q c) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (angularFlux m a V P Q c) atTop (𝓝 0) := by
  have x {L : Filter ℝ} (p : ∀ᶠ r in L, 0 < r)
      (s : Tendsto P L (𝓝 0)) (t : Tendsto Q L (𝓝 0))
      (u : Tendsto (fun r => c * (P r ^ 2 / angularScale m a.E V r)) L (𝓝 0)) :
      Tendsto (angularFlux m a V P Q c) L (𝓝 0) := by
    have g : Tendsto (fun r => a.Q r / a.P r * P r ^ 2) L (𝓝 0) := by
      have j := s.pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at j
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j ?_ ?_
      · filter_upwards [p] with r hr using mul_nonneg
          (div_nonneg (f.lower _ hr).1 (f.pos r hr).le) (sq_nonneg _)
      filter_upwards [p] with r hr using mul_le_of_le_one_left (sq_nonneg _)
        ((div_le_one (f.pos _ hr)).mpr (f.components r hr).2.le)
    simpa only [mul_zero, sub_zero, add_zero] using! ((s.mul t).sub g).add u
  constructor
  · apply x (L := 𝓝[>] 0) self_mem_nhdsWithin b.leftP b.leftQ
    rcases i with i|i
    · simpa only [i, zero_mul] using tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ))
    simpa only [mul_zero] using (h.origin b f i e l).const_mul c
  · apply x (eventually_gt_atTop 0) b.rightP b.rightQ
    simpa only [mul_zero] using ((b.rightP.pow 2).div_atTop f.scale_top).const_mul c

end Zitter.BoundElectron
