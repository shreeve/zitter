/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LeptonMoments

/-!
# A certified heavy-lepton approximation

For any internal lepton at least twice the external mass, the leading
term and first logarithmic correction give an upper bound. The error is
at most d³ (2 - log d) / 125 with d the squared mass ratio.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Real Set MeasureTheory Hadronic

variable {d : ℝ}

/-- Leading and first logarithmic terms, in units (α/π)². -/
def approximation (d : ℝ) := d/45 + d^2*(log d/140 + 9/19600)

private theorem total_error (hd : 0 < d) (hu : d ≤ 1 / 4) :
    (4/5 - 3*d*((-log d * (3/35) + 212/1225) - 25/12 * (3/35))) -
      (∫ z : ℝ in Ioo 0 1, numerator z * weight (d*inversePair z)) ∈
        Icc 0 (21*d^2*(-log d * (4/315) + 2299/99225)) := by
  have i := profile_integrable 0
  have j := (profile_integrable 1).const_mul (25/12)
  have k := ((log_profile_area 0 hd).1.sub' j).const_mul (3*d)
  have g := (log_profile_area 1 hd).1.const_mul (21*d^2)
  have l := reduced_integrable hd
  let f := fun z => (profile 0 z - 3*d*(logProfile 1 d z - 25/12 * profile 1 z)) -
    numerator z * weight (d*inversePair z)
  have t : (∫ z : ℝ in Ioo 0 1, f z) ∈ Icc 0 (∫ z : ℝ in Ioo 0 1, 21*d^2*logProfile 2 d z) :=
    ⟨setIntegral_nonneg measurableSet_Ioo (fun _ hz => (integrand_remainder hd hu hz).1),
      setIntegral_mono_on ((i.sub' k).sub' l) g measurableSet_Ioo
        (fun _ hz => (integrand_remainder hd hu hz).2)⟩
  unfold f at t
  rw [integral_sub (i.sub' k) l, integral_sub i k, integral_const_mul, integral_const_mul,
    integral_sub (log_profile_area 0 hd).1 j, integral_const_mul,
    profile_areas.1,profile_areas.2.1,(log_profile_values hd).1,(log_profile_values hd).2] at t
  exact t

/-- Two explicit terms with a signed remainder, without an asymptotic
placeholder. The squared external-to-internal mass ratio ranges over (0,1/4]. -/
theorem heavy_bound (hd : 0 < d) (hu : d ≤ 1 / 4) :
    approximation d - lepton d ∈ Icc 0 (d^3*(2-log d)/125) := by
  obtain ⟨l,r⟩ := total_error hd hu
  have n : 0 ≤ -log d := neg_nonneg.mpr (log_nonpos hd.le (by linarith))
  rw [approximation, lepton_reduced hd]
  constructor
  · linarith only [mul_nonneg hd.le l]
  · linarith only [mul_le_mul_of_nonneg_left r hd.le, mul_nonneg (pow_nonneg hd.le 3) n,
      pow_nonneg hd.le 3]

/-- The leading heavy approximation by itself always overshoots in
this regime, as does any still larger proposed coefficient. -/
theorem below_leading (hd : 0 < d) (hu : d ≤ 1 / 4) : lepton d < d/45 := by
  have t : log d ≤ -3/4 := by linarith [log_le_sub_one_of_pos hd]
  have n : log d/140 + 9/19600 < 0 := by linarith
  have h := (heavy_bound hd hu).1
  unfold approximation at h
  linarith only [h, mul_neg_of_pos_of_neg (sq_pos_of_pos hd) n]

end Zitter.ElectronLoop
