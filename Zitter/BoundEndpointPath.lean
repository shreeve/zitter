/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRemote

/-!
# A continuous two-parameter family of nuclei with two shells
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z w t R S r : ℝ}

theorem endpoint_distance (p : 0 < R) (q : 0 < S) (a : w ∈ Icc 0 z) (b : t ∈ Icc 0 z)
    (hr : 0 < r) :
    |shells (endpoints z w R.toNNReal) r - shells (endpoints z t S.toNNReal) r| ≤
      z * |R⁻¹ - S⁻¹| + |w - t| / r := by
  have d : |(max r S)⁻¹ - (max r R)⁻¹| ≤ |R⁻¹ - S⁻¹| := by
    rw [inverse_max hr p, inverse_max hr q, abs_sub_comm]
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (R⁻¹ - S⁻¹))] using
      abs_min_sub_min_le_max r⁻¹ R⁻¹ r⁻¹ S⁻¹
  have e : |r⁻¹ - (max r S)⁻¹| ≤ r⁻¹ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hr (le_max_left _ _)))]
    exact sub_le_self _ (inv_nonneg.mpr (hr.trans_le (le_max_left _ _)).le)
  rw [endpoints_potential a.1 a.2 _ hr, endpoints_potential b.1 b.2 _ hr,
    Real.coe_toNNReal _ p.le, Real.coe_toNNReal _ q.le,
    show -((z - w) * r⁻¹ + w * (max r R)⁻¹) - -((z - t) * r⁻¹ + t * (max r S)⁻¹) =
      w * ((max r S)⁻¹ - (max r R)⁻¹) + (w - t) * (r⁻¹ - (max r S)⁻¹) by ring,
    div_eq_mul_inv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg a.1]
  exact add_le_add (mul_le_mul a.2 d (abs_nonneg _) (a.1.trans a.2))
    (mul_le_mul_of_nonneg_left e (abs_nonneg _))

theorem endpoint_continuous {R w : ℝ → ℝ} {D : Set ℝ}
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (p : ∀ x ∈ D, 0 < R x) (a : ∀ x ∈ D, w x ∈ Icc 0 z)
    (c : ContinuousOn R D) (d : ContinuousOn w D) :
    ContinuousOn (fun x => (orbital (endpoints z (w x) (R x).toNNReal) m).E) D := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have j := (c.inv₀ (fun y hy => (p y hy).ne') x hx).tendsto
  have q := (d x hx).tendsto
  have t := ((j.sub_const (R x)⁻¹).abs.const_mul z).add
    ((q.sub_const (w x)).abs.const_mul (m * z / root z))
  simp only [Pi.inv_apply, sub_self, abs_zero, mul_zero, add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have i := endpoints_total (a x hx).1 (a x hx).2 (R x).toNNReal
  have b := endpoints_total (a y hy).1 (a y hy).2 (R y).toNNReal
  have v := potential_stability _ _ hm (by rwa [i]) (by rwa [i])
    (b.trans i.symm) (abs_nonneg (w y - w x)) (fun _ hr =>
      endpoint_distance (p y hy) (p x hx) (a y hy) (a x hx) hr)
  rw [i] at v
  rw [Real.dist_eq]
  exact v

end Zitter.BoundElectron
