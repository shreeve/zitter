/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRange

/-!
# The thin-shell calibration curve
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- The upper envelope as a function of the rms radius R >= 0. -/
def shellEnergy (m z R : ℝ) := (orbital (singleShell z R.toNNReal) m).E

variable {m z r R S : ℝ}

theorem simple_potential (hz : 0 < z) (hR : 0 ≤ R) (r : ℝ) :
    shells (singleShell z R.toNNReal) r = -(z * (max r R)⁻¹) := by
  rw [shells, single_eval hz.le, Real.coe_toNNReal _ hR]

theorem shell_fit (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (R : ℝ) :
    Fits m z (shells (singleShell z R.toNNReal)) (orbital (singleShell z R.toNNReal) m) := by
  have a := single_total hz.le R.toNNReal
  simpa only [a] using orbital_spec (singleShell z R.toNNReal) hm (by rwa [a]) (by rwa [a])

theorem shell_zero (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    shellEnergy m z 0 = m * root z := by
  have f := shell_fit hm hz hu 0
  exact f.radial.energy_of_point f.regular f.pos f.energy f.bound f.source hz hu
    (by simpa only [Real.toNNReal_zero, singleShell] using shells_atom z hz)

theorem shell_rises (hm : 0 < m) (hz : 0 < z) (hu : z < 1) :
    StrictMonoOn (shellEnergy m z) (Ici 0) := by
  intro R hR S hS i
  have h := (mem_Ici.mp hR).trans_lt i
  have x := single_total hz.le R.toNNReal
  have e := sharp_rms_ceiling (singleShell z R.toNNReal) hm (by rwa [x]) (by rwa [x])
    (A := S.toNNReal) (by rwa [Real.coe_toNNReal _ h.le]) (single_int _ _ _) (by
      rw [single_eval hz.le, x, Real.coe_toNNReal _ h.le, Real.coe_toNNReal _ hR]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR i.le 2) hz.le)
  rw [x] at e
  refine e.1.lt_of_ne (fun k => ?_)
  have t := congrArg (fun μ => ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) (e.2.mp k)
  rw [single_eval hz.le, single_eval hz.le, Real.coe_toNNReal _ h.le,
    Real.coe_toNNReal _ hR] at t
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ i hR (by decide : (2 : ℕ) ≠ 0)) hz).ne t

theorem shell_shallow (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (hR : 0 < R) :
    m - z / R ≤ shellEnergy m z R := by
  have f := shell_fit hm hz hu R
  by_contra! h
  let a := orbital (singleShell z R.toNNReal) m
  change a.E < _ at h
  have j : 0 ≤ -a.Q 1 := by
    apply from_left (H := fun r => -a.Q r) one_pos (by simpa [a] using f.regular.leftQ.neg)
      (fun _ hr => (f.radial.lower _ hr).neg)
    intro r hr _
    have v := mul_le_mul_of_nonneg_left (inv_anti₀ hR (le_max_right r _)) hz.le
    rw [simple_potential hz hR.le]
    change 0 ≤ -((a.E - m - -(z * (max r R)⁻¹)) * a.P r - a.Q r / r)
    rw [div_eq_mul_inv] at h
    exact neg_nonneg.mpr (sub_nonpos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg (by linarith only [v, h]) (f.pos r hr).le).trans
        (div_nonneg (f.lower r hr).1 hr.le)))
  exact (f.small_pos one_pos).not_ge (neg_nonneg.mp j)

theorem inverse_max (hr : 0 < r) (hR : 0 < R) :
    (max r R)⁻¹ = min r⁻¹ R⁻¹ := by
  rcases le_total r R with h|h
  · rw [max_eq_right h, min_eq_right (inv_anti₀ hr h)]
  · rw [max_eq_left h, min_eq_left (inv_anti₀ hR h)]

theorem shell_stable (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (hR : 0 < R) (hS : 0 < S) :
    |shellEnergy m z R - shellEnergy m z S| ≤ z * |R⁻¹ - S⁻¹| := by
  have e (r : ℝ) (hr : 0 < r) :
      |shells (singleShell z R.toNNReal) r - shells (singleShell z S.toNNReal) r| ≤
        z * |R⁻¹ - S⁻¹| + 0 / r := by
    rw [simple_potential hz hR.le, simple_potential hz hS.le, inverse_max hr hR,
      inverse_max hr hS, neg_sub_neg, abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos hz,
      zero_div, add_zero]
    apply mul_le_mul_of_nonneg_left _ hz.le
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (R⁻¹ - S⁻¹))] using
      abs_min_sub_min_le_max r⁻¹ R⁻¹ r⁻¹ S⁻¹
  have y := single_total hz.le S.toNNReal
  have i := potential_stability (singleShell z S.toNNReal) (singleShell z R.toNNReal)
    hm (by rwa [y]) (by rwa [y]) ((single_total hz.le _).trans y.symm) le_rfl e
  rwa [mul_zero, add_zero] at i

end Zitter.BoundElectron
