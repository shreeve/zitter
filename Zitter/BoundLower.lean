/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSlope

/-!
# A lower variational estimate from the actual bound state
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E z r : ℝ} {V P Q : ℝ → ℝ}

/-- The integrated derivative vanishes. Only a lower bound for the
derivative has to be integrable. -/
theorem ray_below {F B : ℝ → ℝ} (hl : Tendsto F (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto F atTop (𝓝 0)) (i : IntegrableOn B (Ioi 0))
    (hd : ∀ r, 0 < r → ∃ y, HasDerivAt F y r ∧ B r ≤ y) :
    (∫ r in Ioi (0 : ℝ), B r) ≤ 0 := by
  let G := fun x => if x = 0 then 0 else -F x
  have e (x : ℝ) (hx : 0 < x) : G x = -F x := by simp [G, hx.ne']
  have c : ContinuousWithinAt G (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show G 0 = 0 by simp [G]]
    have l : Tendsto (fun x => -F x) (𝓝[>] 0) (𝓝 0) := by simpa using hl.neg
    exact l.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (e x hx).symm)
  have d (x : ℝ) (hx : 0 < x) : ∃ y, HasDerivAt G y x ∧ y ≤ -B x := by
    obtain ⟨y, k, j⟩ := hd x hx
    refine ⟨_, k.neg.congr_of_eventuallyEq ?_, neg_le_neg j⟩
    filter_upwards [lt_mem_nhds hx] with t ht using e t ht
  have t : Tendsto G atTop (𝓝 0) := by
    have a : Tendsto (fun x => -F x) atTop (𝓝 0) := by simpa using hr.neg
    exact a.congr' (by filter_upwards [eventually_gt_atTop 0] with x hx using (e x hx).symm)
  have h := split_ray one_pos c (show G 0 = 0 by simp [G])
    (fun r r' => (d r r').choose_spec.1.continuousAt) t i.neg (fun _ hr _ => d _ hr)
  simpa only [Pi.neg_apply, integral_neg, neg_nonneg] using h

theorem Radial.swing_deriv (h : Radial m E V P Q) (hz : 0 < z) (hu : z < 1) (hr : 0 < r) :
    HasDerivAt (swing z P Q)
      (2 * (V r - point z r - (E - m * root z)) * density P Q r +
        2 * (E - V r) * turn z P Q r) r := by
  rw [funext (swing_form hz hu P Q), turn_form hz hu]
  have i := ((h.upper r hr).pow 2).sub ((h.lower r hr).pow 2)
  have j := ((h.upper r hr).const_mul 2).mul (h.lower r hr)
  refine ((i.const_mul z).sub (j.const_mul (root z))).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one,
    point, density, flow, balance]
  field_simp
  ring

theorem swing_limit_zero {l : Filter ℝ} (z : ℝ)
    (u : Tendsto P l (𝓝 0)) (w : Tendsto Q l (𝓝 0)) :
    Tendsto (swing z P Q) l (𝓝 0) := by
  unfold swing tilt parallelPart
  simpa only [add_zero, sub_zero, mul_zero] using
    ((((u.const_mul (ratio z)).sub w).const_mul (1 + root z)).mul (u.add (w.const_mul (ratio z))))

theorem Radial.state_lower (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (hz : 0 < z) (hu : z < 1) (hE : 0 < E) (v : Source V)
    {B : ℝ → ℝ} (i : IntegrableOn B (Ioi 0))
    (k : ∀ r, 0 < r → B r ≤ (V r - point z r) * density P Q r) :
    (∫ r in Ioi (0 : ℝ), B r) ≤ (E - m * root z) * weight P Q := by
  have j := l.norm.integrable.const_mul (E - m * root z)
  have o : IntegrableOn (fun r => B r - (E - m * root z) * density P Q r) (Ioi 0) :=
    i.integrable.sub j
  have r : (∫ r in Ioi (0 : ℝ), 2 * (B r - (E - m * root z) * density P Q r)) ≤ 0 := by
    refine ray_below (swing_limit_zero z d.leftP d.leftQ) (swing_limit_zero z d.rightP d.rightQ)
      (o.integrable.const_mul _) ?_
    intro r hr
    refine ⟨_, h.swing_deriv hz hu hr, ?_⟩
    have t : 0 ≤ turn z P Q r := by have := root_pos hz hu; unfold turn; positivity
    linarith only [k r hr, mul_nonneg (by linarith [v.nonpos hr] : 0 ≤ E - V r) t]
  rw [integral_const_mul, integral_sub i j, integral_const_mul, ← weight] at r
  linarith

end Zitter.BoundElectron
