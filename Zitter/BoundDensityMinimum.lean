/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDensityError

/-!
# An exact minimum principle using only a radial probability curve
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {n V : ℝ → ℝ} {m z : ℝ} {a : Orbital}

/-- A nonnegative local remainder accounts for the entire excess above
the 1s energy. No trial spinor and no negative-energy projection enter. -/
theorem Fits.density_error (f : Fits m z V a) (u : TrialDensity n) :
    IntegrableOn (densityError m a n) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), densityError m a n r) =
      (densityEnergy m V n - a.E) * ∫ r in Ioi (0 : ℝ), n r := by
  have i : IntegrableOn (fun r => densityKinetic m n r + V r * n r) (Ioi 0) :=
    (u.kinetic_int f.mass).add (u.potential_int f)
  have j := u.norm.integrable.const_mul a.E
  have c : ContinuousOn n (Ioi 0) := fun _ hr =>
    (u.diff _ hr).continuousAt.continuousWithinAt
  have d := ((u.kinetic_cont m).add ((potential_continuous f.concave).mul c)).sub
    (continuousOn_const (c := a.E) |>.mul c)
  have x := ray_partition (f.error_end (L := 𝓝[>] 0) self_mem_nhdsWithin u.limits.1)
    (f.error_end (eventually_gt_atTop _) u.limits.2) (i.integrable.sub j) d
    (fun _ hr => f.error_nonneg _ hr) (fun _ hr => f.error_flux u hr)
  refine ⟨x.1, x.2.trans ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub i j, integral_const_mul, densityEnergy, sub_mul, div_mul_cancel₀ _ u.live.ne']

theorem Fits.density_bound (f : Fits m z V a) (u : TrialDensity n) :
    a.E ≤ densityEnergy m V n ∧
    (a.E = densityEnergy m V n ↔ ∀ r, 0 < r → densityError m a n r = 0) := by
  have p := fun r hr => f.error_nonneg n (r := r) hr
  obtain ⟨i, j⟩ := f.density_error u
  have t : 0 ≤ ∫ r in Ioi (0 : ℝ), densityError m a n r := setIntegral_nonneg measurableSet_Ioi p
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (t.trans_eq j) u.live), ?_⟩
  constructor
  · intro e
    rw [e, sub_self, zero_mul] at j
    exact zero_on_ray i p (fun _ hr => f.error_cont u hr) j
  intro e
  rw [setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi (g := fun _ => (0 : ℝ))
    (fun r hr => e r hr), integral_zero] at j
  exact (sub_eq_zero.mp ((mul_eq_zero.mp j.symm).resolve_right u.live.ne')).symm

theorem Fits.density_exact (f : Fits m z V a) :
    densityEnergy m V (density a.P a.Q) = a.E := by
  exact ((f.density_bound f.trial).2.mpr fun r hr =>
    (f.error_zero_iff f.trial hr).mpr (mul_comm _ _)).symm

/-- Every minimizer has the same shape, even though all nonnegative trial
curves are permitted, including ones with zeros. -/
theorem Fits.density_unique (f : Fits m z V a) (u : TrialDensity n)
    (e : densityEnergy m V n = a.E) :
    ∃ k : ℝ, 0 < k ∧ ∀ r, 0 < r → n r = k * density a.P a.Q r := by
  have v := (f.density_bound u).2.mp e.symm
  have d (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun s => n s / density a.P a.Q s) 0 r := by
    have i := (f.radial.density_deriv hr).differentiableAt
    refine ((u.diff r hr).hasDerivAt.fun_div i.hasDerivAt
      (density_positive (f.pos _ hr) _).ne').congr_deriv ?_
    rw [(f.error_zero_iff u hr).mp (v _ hr), sub_self, zero_div]
  let k := n 1 / density a.P a.Q 1
  have j (r : ℝ) (hr : 0 < r) : n r = k * density a.P a.Q r :=
    (div_eq_iff (density_positive (f.pos _ hr) _).ne').mp
      (isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
        (fun _ hx => (d _ hx).differentiableAt.differentiableWithinAt)
        (fun _ hx => (d _ hx).deriv) hr (mem_Ioi.mpr one_pos))
  refine ⟨k, ?_, j⟩
  have y := u.live
  rw [setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (g := fun r => k * density a.P a.Q r)
    (fun r hr => j r hr), integral_const_mul, ← weight] at y
  exact pos_of_mul_pos_left y (f.radial.weight_pos f.regular f.localized).le

/-- A density-only variational formula for the least level among all
integer partial waves. The minimizing class is independent of the source. -/
theorem density_minimum (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    IsLeast (densityEnergy m (shells μ) '' {n | TrialDensity n})
      (sInf (finiteLevels m (shells μ))) := by
  have f := orbital_spec μ hm hz hu
  rw [f.finite_least.csInf_eq]
  refine ⟨⟨_, f.trial, f.density_exact⟩, ?_⟩
  rintro _ ⟨n, u, rfl⟩
  exact (f.density_bound u).1

end Zitter.BoundElectron
