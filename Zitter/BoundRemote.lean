/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticInverse

/-!
# How an endpoint shell changes the energy and magnetic reading
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z w B : ℝ} {H : ℝ≥0}

theorem remote_magnetic (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (p : 0 < w) (q : w ≤ z) (h : 0 < (H : ℝ)) :
    inferred (magneticG (endpoints z w H) B m) ≤
      ((orbital (endpoints z w H) m).E + z / (H : ℝ)) / m := by
  have i := endpoints_total p.le q H
  have f := orbital_spec (endpoints z w H) hm (by rwa [i]) (by rwa [i])
  rw [le_div_iff₀ hm]
  rcases q.eq_or_lt with x|x
  · subst w
    have a := (one_probe_probability _ f.charge f.subcritical hm f.above hB
      f.cartesian f.regular f.pos).2.2.1
    have b : inferred (magneticG (endpoints z z H) B m) < 1 := by
      unfold inferred magneticG
      linarith only [a]
    have j : endpoints z z H = singleShell z H := by simp [endpoints, singleShell]
    rw [j] at b ⊢
    have k := shell_shallow hm hz hu h
    rw [shellEnergy, Real.toNNReal_coe] at k
    linarith only [mul_lt_mul_of_pos_right b hm, k]
  have n := sub_pos.mpr x
  have y : z - w < 1 := by linarith
  have g := orbital_spec (singleShell (z - w) 0) hm (by rwa [single_total n.le])
    (by rwa [single_total n.le])
  have k := (f.offset_order g (c := z / (H : ℝ)) (fun r hr => by
    rw [endpoints_potential p.le q H hr, singleShell, shells_atom _ n hr, point, neg_div,
      div_eq_mul_inv, div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left (inv_anti₀ h (le_max_right r (H : ℝ))) p.le,
      mul_le_mul_of_nonneg_right q (inv_nonneg.mpr h.le)])).1
  rw [g.radial.energy_of_point g.regular g.pos g.energy g.bound g.source n y (shells_atom _ n)] at k
  have a := endpoints_magnetic hm hB p x hu H
  unfold diracG at a
  unfold inferred
  linarith only [mul_le_mul_of_nonneg_right a hm.le, k]

theorem endpoints_strict (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (h : 0 < (H : ℝ)) :
    StrictMonoOn (fun w => (orbital (endpoints z w H) m).E) (Icc 0 z) := by
  intro w hw t ht d
  have j := endpoints_total hw.1 hw.2 H
  have k := endpoints_total ht.1 ht.2 H
  have f := orbital_spec (endpoints z w H) hm (by rwa [j]) (by rwa [j])
  have g := orbital_spec (endpoints z t H) hm (by rwa [k]) (by rwa [k])
  have v := g.offset_order f (c := 0) (fun r hr => by
    rw [endpoints_potential hw.1 hw.2 H hr, endpoints_potential ht.1 ht.2 H hr]
    linarith only [mul_nonneg (sub_nonneg.mpr d.le)
      (sub_nonneg.mpr (inv_anti₀ hr (le_max_left r (H : ℝ))))])
  refine (sub_nonpos.mp v.1).lt_of_ne ?_
  intro u
  have a := v.2 (sub_eq_zero.mpr u) _ (half_pos h)
  rw [endpoints_potential hw.1 hw.2 H (half_pos h),
    endpoints_potential ht.1 ht.2 H (half_pos h), max_eq_right (half_le_self h.le)] at a
  linarith only [a, mul_pos (sub_pos.mpr d)
    (sub_pos.mpr (inv_strictAnti₀ (half_pos h) (half_lt_self h)))]

end Zitter.BoundElectron
