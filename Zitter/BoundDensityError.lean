/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTrialDensity

/-!
# An exact local error for the scalar variational principle
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {n V : ℝ → ℝ} {m r z : ℝ} {a : Orbital}

def densityError (m : ℝ) (a : Orbital) (n : ℝ → ℝ) (r : ℝ) :=
  densityKinetic m n r - localPlane (m * n r) (n r / r) (deriv n r) (a.Q r / a.P r)

theorem Fits.angle_interior (f : Fits m z V a) (hr : 0 < r) :
    a.Q r / a.P r ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (f.small_pos hr) (f.pos _ hr), (div_lt_one (f.pos _ hr)).mpr (f.components _ hr).2⟩

theorem Fits.error_nonneg (f : Fits m z V a) (n : ℝ → ℝ) (hr : 0 < r) :
    0 ≤ densityError m a n r :=
  sub_nonneg.mpr (localPlane_le _ _ _ (Ioo_subset_Icc_self (f.angle_interior hr)))

theorem Fits.error_cont (f : Fits m z V a) (u : TrialDensity n) (hr : 0 < r) :
    ContinuousAt (densityError m a n) r := by
  have g := (u.kinetic_cont m).continuousAt (lt_mem_nhds hr)
  have h := (u.diff _ hr).continuousAt
  have p := u.cont.continuousAt (lt_mem_nhds hr)
  have q := (f.radial.ratio_deriv hr (f.pos _ hr)).continuousAt
  have i : (1 : ℝ) + (a.Q r / a.P r) ^ 2 ≠ 0 := by positivity
  exact g.sub ((((continuousAt_const.mul h).mul (continuousAt_const.sub (q.pow 2))).add
    ((continuousAt_const.mul (h.div continuousAt_id hr.ne')).mul q)).div
      (continuousAt_const.add (q.pow 2)) i |>.sub (p.mul (continuous_arctan.continuousAt.comp q)))

theorem Fits.error_zero_iff (f : Fits m z V a) (u : TrialDensity n) (hr : 0 < r) :
    densityError m a n r = 0 ↔
    deriv n r * density a.P a.Q r = n r * deriv (density a.P a.Q) r := by
  let y := a.Q r / a.P r
  have p := f.angle_interior hr
  have h := u.nonneg _ hr
  rw [densityError, densityKinetic, sub_eq_zero]
  have i : localKinetic (m * n r) (n r / r) (deriv n r) =
      localPlane (m * n r) (n r / r) (deriv n r) y ↔
      deriv n r * (1 + y ^ 2) = 2 * (n r / r) * (1 - y ^ 2) - 4 * (m * n r) * y :=
    ⟨localKinetic_stationary p, localKinetic_match (mul_nonneg f.mass.le h)
      (div_nonneg h hr.le) (Ioo_subset_Icc_self p)⟩
  rw [i, (f.radial.density_deriv hr).deriv]
  unfold y density flow balance
  have := f.pos r hr
  field_simp
  constructor <;> intro t <;> linarith only [t]

theorem Fits.error_flux (f : Fits m z V a) (u : TrialDensity n) (hr : 0 < r) :
    HasDerivAt (fun s => -(arctan (a.Q s / a.P s) * n s))
      ((densityKinetic m n r + V r * n r - a.E * n r) - densityError m a n r) r := by
  have p := (hasDerivAt_arctan _).comp r (f.radial.ratio_deriv hr (f.pos _ hr))
  refine ((p.mul (u.diff r hr).hasDerivAt).neg).congr_deriv ?_
  simp only [densityError, localPlane, Function.comp_apply]
  have := f.pos r hr
  field_simp
  ring

theorem Fits.error_end (f : Fits m z V a) {L : Filter ℝ} (p : ∀ᶠ r in L, 0 < r)
    (h : Tendsto n L (𝓝 0)) :
    Tendsto (fun r => -(arctan (a.Q r / a.P r) * n r)) L (𝓝 0) := by
  have y := h.abs.const_mul (π / 4)
  rw [abs_zero, mul_zero] at y
  refine squeeze_zero_norm' ?_ y
  filter_upwards [p] with r hr
  have i := f.angle_interior hr
  rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (arctan_pos.mpr i.1)]
  exact mul_le_mul_of_nonneg_right ((arctan_mono i.2.le).trans_eq arctan_one) (abs_nonneg _)

end Zitter.BoundElectron
