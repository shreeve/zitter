/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialTest

/-!
# Smooth local square roots of complex functions

Normalize by the value at the center before taking the logarithm.
Only the germ of the square root is used. A smooth extension makes
it possible to apply global derivative formulas without imposing a
global branch choice or any condition on the nodal set.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology

private theorem extend_germ {f : Spacetime → ℂ} {x : Spacetime}
    (hf : ContDiffAt ℝ 2 f x) :
    ∃ g : Spacetime → ℂ, ContDiff ℝ 2 g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.eventually (by decide))
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun z => b z • f z, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ tsupport b
    · rw [b.tsupport_eq] at h
      have hz : ContDiffAt ℝ 2 f z := ball h
      exact (b.contDiff (n := 2)).contDiffAt.smul hz
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [hy]
  filter_upwards [b.eventuallyEq_one] with y hy
  simp [hy]

/-- Every nonzero C² germ on space-time has a local C² complex
square root, represented by a globally smooth-enough function. -/
theorem local_square_root {f : Spacetime → ℂ} {x : Spacetime}
    (hf : ContDiffAt ℝ 2 f x) (ne : f x ≠ 0) :
    ∃ g : Spacetime → ℂ, ContDiff ℝ 2 g ∧
      ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g y ^ 2 = f y := by
  let v (z : Spacetime) := f z * (f x)⁻¹
  have hv : ContDiffAt ℝ 2 v x := hf.mul contDiffAt_const
  have v1 : v x = 1 := mul_inv_cancel₀ ne
  have l : ContDiffAt ℝ 2 (fun z => Complex.log (v z)) x :=
    ((Complex.contDiffAt_log (show v x ∈ Complex.slitPlane by
      rw [v1]; exact Complex.one_mem_slitPlane)).restrict_scalars ℝ).comp x hv
  let w (z : Spacetime) := Complex.exp ((Complex.log (f x) + Complex.log (v z)) * (2:ℂ)⁻¹)
  have hw : ContDiffAt ℝ 2 w x :=
    (((contDiffAt_const (c := Complex.log (f x))).add l).mul contDiffAt_const).cexp
  obtain ⟨g, hg, eg⟩ := extend_germ hw
  refine ⟨g, hg, ?_⟩
  filter_upwards [eg, hv.continuousAt.eventually_ne (v1.trans_ne one_ne_zero)] with z e nz
  rw [e]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  unfold w
  rw [sq, ← Complex.exp_add, show ∀ y : ℂ, y * (2:ℂ)⁻¹ + y * (2:ℂ)⁻¹ = y by intro; ring,
    Complex.exp_add, Complex.exp_log ne, Complex.exp_log nz]
  unfold v
  field_simp

end Zitter.SelfField
