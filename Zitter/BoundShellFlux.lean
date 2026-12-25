/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnEnergy

/-!
# A virial identity across the surface of a charged shell
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E R z r : ℝ} {P Q V : ℝ → ℝ} {a : Orbital}

/-- The primitive may have one corner at a positive radius and may
be specified only by limits at the two ends. -/
theorem ray_join {F B : ℝ → ℝ} (p : 0 < R)
    (hl : Tendsto F (𝓝[>] 0) (𝓝 0)) (hr : Tendsto F atTop (𝓝 0))
    (hc : ∀ r, 0 < r → ContinuousAt F r) (i : IntegrableOn B (Ioi 0))
    (hd : ∀ r, 0 < r → r ≠ R → ∃ y, HasDerivAt F y r ∧ B r ≤ y) :
    (∫ r in Ioi (0 : ℝ), B r) ≤ 0 := by
  let G := fun x => if x = 0 then 0 else -F x
  have e (x : ℝ) (hx : 0 < x) : G x = -F x := by simp [G, hx.ne']
  have c : ContinuousWithinAt G (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show G 0 = 0 by simp [G]]
    have l : Tendsto (fun x => -F x) (𝓝[>] 0) (𝓝 0) := by simpa using hl.neg
    exact l.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (e x hx).symm)
  have d (x : ℝ) (hx : 0 < x) (n : x ≠ R) : ∃ y, HasDerivAt G y x ∧ y ≤ -B x := by
    obtain ⟨y, k, j⟩ := hd x hx n
    refine ⟨_, k.neg.congr_of_eventuallyEq ?_, neg_le_neg j⟩
    filter_upwards [lt_mem_nhds hx] with t ht using e t ht
  have t : Tendsto G atTop (𝓝 0) := by
    have a : Tendsto (fun x => -F x) atTop (𝓝 0) := by simpa using hr.neg
    exact a.congr' (by filter_upwards [eventually_gt_atTop 0] with x hx using (e x hx).symm)
  have cont (x : ℝ) (hx : 0 < x) : ContinuousAt G x := by
    refine (hc x hx).neg.congr ?_
    filter_upwards [lt_mem_nhds hx] with y hy using (e y hy).symm
  have h := split_ray p c (show G 0 = 0 by simp [G]) cont t i.neg d
  simpa only [Pi.neg_apply, integral_neg, neg_nonneg] using h

/-- Primitive for a scaling identity. H is the effective charge -rV.
This choice handles both a surface sheet and a filled sphere. -/
def dilationFlux (m E : ℝ) (H P Q : ℝ → ℝ) (r : ℝ) :=
  (E * r + H r) * density P Q r - m * (r * balance P Q r) - flow P Q r

theorem dilation_flux_limits (d : Regular P Q) (l : Localized P Q) (m E : ℝ)
    {H : ℝ → ℝ} (c : Continuous H) (u : ∀ r, R ≤ r → H r = z) :
    Tendsto (dilationFlux m E H P Q) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (dilationFlux m E H P Q) atTop (𝓝 0) := by
  have x := tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have v := d.density_limits
  have b := (d.leftP.pow 2).sub (d.leftQ.pow 2)
  constructor
  · have t := ((x.const_mul E).add
      (c.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto).mul v.1
    simpa only [mul_zero, sub_zero, zero_mul] using!
      (t.sub ((x.mul b).const_mul m)).sub ((d.leftP.const_mul 2).mul d.leftQ)
  · have t := ((l.tail.const_mul E).add (v.2.const_mul z)).sub (l.scalar_tail.const_mul m)
    have h := t.sub ((d.rightP.const_mul 2).mul d.rightQ)
    simp only [mul_zero, zero_add, sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop R] with r hr
    dsimp only [dilationFlux, flow]
    rw [u r hr]
    ring

theorem Radial.dilation_flux_step (h : Radial m E V P Q) (hr : 0 < r)
    {H : ℝ → ℝ} {y k : ℝ} (v : H r = -r * V r)
    (j : HasDerivAt H y r) (f : y * density P Q r = k) :
    HasDerivAt (dilationFlux m E H P Q)
      (E * density P Q r + k - m * balance P Q r) r := by
  have a := (hasDerivAt_id' r).const_mul E
  have b := ((hasDerivAt_id' r).mul (((h.upper r hr).pow 2).sub
    ((h.lower r hr).pow 2))).const_mul m
  have c := ((h.upper r hr).const_mul 2).mul (h.lower r hr)
  refine ((((a.add j).mul (h.density_deriv hr)).sub b).sub c).congr_deriv ?_
  rw [← f]
  simp only [v, Pi.add_apply, density, flow, balance, Pi.sub_apply, Pi.pow_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

end Zitter.BoundElectron
