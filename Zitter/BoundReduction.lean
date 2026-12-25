/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundImaging

/-!
# A virial identity for the residual finite-size correction
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z m E r : ℝ} {V P Q : ℝ → ℝ}

/-- Relative current, averaged in the radial probability measure. -/
def meanSpeed (P Q : ℝ → ℝ) :=
  (∫ r in Ioi (0 : ℝ), flow P Q r) / weight P Q

/-- Missing effective point charge weighted by the azimuthal current. -/
def deficitFlow (z : ℝ) (V P Q : ℝ → ℝ) (r : ℝ) :=
  (z - effective V r) * flow P Q r

def meanDeficit (z : ℝ) (V P Q : ℝ → ℝ) :=
  (∫ r in Ioi (0 : ℝ), deficitFlow z V P Q r) / weight P Q

theorem missing_strength (hr : 0 < r) (v : point z r ≤ V r ∧ V r ≤ 0) :
    0 ≤ z - effective V r ∧ z - effective V r ≤ z := by
  have t := (div_le_iff₀ hr).mp (show -z / r ≤ V r from v.1)
  unfold effective
  constructor <;> nlinarith [v.2]

theorem Radial.deficit_int (h : Radial m E V P Q) (l : Localized P Q)
    (v : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (c : ConcaveOn ℝ (Ioi 0) (effective V)) :
    IntegrableOn (deficitFlow z V P Q) (Ioi 0) := by
  have j : ContinuousOn (deficitFlow z V P Q) (Ioi 0) :=
    (continuousOn_const.sub (c.continuousOn isOpen_Ioi)).mul
      (fun _ hr => (h.flow_cont hr).continuousWithinAt)
  apply Integrable.mono' ((h.flow_int l).integrable.abs.const_mul z)
    (j.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  obtain ⟨a, b⟩ := missing_strength hr (v r hr)
  rw [Real.norm_eq_abs, deficitFlow, abs_mul, abs_of_nonneg a]
  exact mul_le_mul_of_nonneg_right b (abs_nonneg _)

theorem Radial.scalar_flux (h : Radial m E V P Q) (z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r => r * balance P Q r)
      (balance P Q r + 2 * density P Q r - 4 * E * moment P Q r -
        2 * z * flow P Q r + 2 * deficitFlow z V P Q r) r := by
  refine ((hasDerivAt_id' r).mul (((h.upper r hr).pow 2).sub
    ((h.lower r hr).pow 2))).congr_deriv ?_
  simp only [deficitFlow, effective, flow, density, balance, moment, Pi.sub_apply,
    Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem Localized.scalar_tail (l : Localized P Q) :
    Tendsto (fun x => x * balance P Q x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using l.tail.neg)
    l.tail ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    simpa only [mul_neg, Pi.neg_apply] using
      mul_le_mul_of_nonneg_left (abs_le.mp (balance_abs P Q r)).1 hr.le
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_le_mul_of_nonneg_left (abs_le.mp (balance_abs P Q r)).2 hr.le

/-- Multiply the scalar density by radius and integrate its derivative.
No Taylor series in nuclear size, coupling or electron mass. -/
theorem Radial.charge_virial (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (hm : 0 < m)
    (v : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (c : ConcaveOn ℝ (Ioi 0) (effective V)) :
    betaMean P Q + 2 - (E / m) * (1 + 2 * betaMean P Q) -
      2 * z * meanSpeed P Q + 2 * meanDeficit z V P Q = 0 := by
  have hl : Tendsto (fun x => x * balance P Q x) (𝓝[>] 0) (𝓝 0) := by
    unfold balance
    simpa only [id_eq, zero_mul] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul
        ((d.leftP.pow 2).sub (d.leftQ.pow 2))
  have i := h.balance_int l
  have j := l.norm.integrable.const_mul 2
  have k := (h.moment_int l).integrable.const_mul (4 * E)
  have n := (h.flow_int l).integrable.const_mul (2 * z)
  have w := (h.deficit_int l v c).integrable.const_mul 2
  have a : IntegrableOn (fun r => balance P Q r + 2 * density P Q r) (Ioi 0) :=
    i.integrable.add j
  have b : IntegrableOn (fun r => balance P Q r + 2 * density P Q r -
      4 * E * moment P Q r) (Ioi 0) := a.integrable.sub k
  have t : IntegrableOn (fun r => balance P Q r + 2 * density P Q r -
      4 * E * moment P Q r - 2 * z * flow P Q r) (Ioi 0) := b.integrable.sub n
  have u := integrate_ray hl l.scalar_tail (fun _ hr => h.scalar_flux z hr) (t.integrable.add w)
  rw [integral_add t w, integral_sub b n, integral_sub a k, integral_add i j,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    ← weight, ← h.mean_balance d l] at u
  have y := h.magnetic_identity d l
  have p := h.weight_pos d l
  rw [response] at y
  field_simp at y
  unfold meanSpeed meanDeficit
  field_simp
  linarith only [congrArg (· * m) u, congrArg (· * E) y]

end Zitter.BoundElectron
