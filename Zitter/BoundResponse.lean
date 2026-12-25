/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundGround

/-!
# From the radial current to the magnetic response for any central field
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Probability per radial interval, with the common angular normalization suppressed. -/
def density (P Q : ℝ → ℝ) (r : ℝ) : ℝ := P r ^ 2 + Q r ^ 2

/-- Dirac scalar density in the same radial convention. -/
def balance (P Q : ℝ → ℝ) (r : ℝ) : ℝ := P r ^ 2 - Q r ^ 2

/-- Radial part of the current moment. The angular coefficient is checked separately. -/
def moment (P Q : ℝ → ℝ) (r : ℝ) : ℝ := r * P r * Q r

def weight (P Q : ℝ → ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), density P Q r

def betaMean (P Q : ℝ → ℝ) : ℝ := (∫ r in Ioi (0 : ℝ), balance P Q r) / weight P Q

/-- Positive g convention for an electron of charge -e. BoundMagnetic derives this
radial expression from the spin splitting in a weak uniform magnetic field. -/
def response (m : ℝ) (P Q : ℝ → ℝ) : ℝ :=
  (8 * m / 3) * (∫ r in Ioi (0 : ℝ), moment P Q r) / weight P Q

/-- Finite probability and first moment. The endpoint condition kills the flux in
the integrated identity and is verified for every lowest-level Coulomb solution. -/
structure Localized (P Q : ℝ → ℝ) : Prop where
  norm : IntegrableOn (density P Q) (Ioi 0)
  first : IntegrableOn (fun r => r * density P Q r) (Ioi 0)
  tail : Tendsto (fun r => r * density P Q r) atTop (𝓝 0)

variable {m E a r : ℝ} {V P Q : ℝ → ℝ}

theorem Radial.density_cont (h : Radial m E V P Q) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (density P Q) r :=
  ((h.upper r hr).continuousAt.pow 2).add ((h.lower r hr).continuousAt.pow 2)

theorem Radial.weight_pos (h : Radial m E V P Q) (b : Regular P Q) (l : Localized P Q) :
    0 < weight P Q := by
  obtain ⟨r, hr, hn⟩ := b.live
  have hp : 0 < density P Q r := by
    unfold density
    rcases hn with hp | hq
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hq)
  apply (integral_pos_iff_support_of_nonneg (fun _ => add_nonneg (sq_nonneg _)
    (sq_nonneg _)) l.norm).mpr
  rw [Measure.restrict_apply' measurableSet_Ioi]
  apply Measure.measure_pos_of_mem_nhds volume (x := r)
  exact inter_mem ((h.density_cont hr).eventually_ne hp.ne') (lt_mem_nhds hr)

theorem Radial.balance_int (h : Radial m E V P Q) (l : Localized P Q) :
    IntegrableOn (balance P Q) (Ioi 0) := by
  have c : ContinuousOn (balance P Q) (Ioi 0) := fun r hr =>
    (((h.upper r hr).continuousAt.pow 2).sub
      ((h.lower r hr).continuousAt.pow 2)).continuousWithinAt
  apply Integrable.mono' l.norm (c.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards with r
  rw [Real.norm_eq_abs, balance, density, abs_le]
  constructor <;> nlinarith [sq_nonneg (P r), sq_nonneg (Q r)]

theorem Radial.moment_int (h : Radial m E V P Q) (l : Localized P Q) :
    IntegrableOn (moment P Q) (Ioi 0) := by
  have c : ContinuousOn (moment P Q) (Ioi 0) := fun r hr =>
    ((continuousAt_id.mul (h.upper r hr).continuousAt).mul
      (h.lower r hr).continuousAt).continuousWithinAt
  apply Integrable.mono' l.first (c.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, moment, mul_assoc, abs_mul, abs_of_pos (mem_Ioi.mp hr)]
  apply mul_le_mul_of_nonneg_left _ (mem_Ioi.mp hr).le
  rw [density, abs_le]
  constructor <;> nlinarith [sq_nonneg (P r + Q r), sq_nonneg (P r - Q r)]

/-- The potential and energy cancel locally. -/
theorem Radial.flux (h : Radial m E V P Q) (hr : 0 < r) :
    HasDerivAt (fun x => x * density P Q x)
      (density P Q r + 2 * balance P Q r - 4 * m * moment P Q r) r := by
  refine ((hasDerivAt_id' r).mul (((h.upper r hr).pow 2).add
    ((h.lower r hr).pow 2))).congr_deriv ?_
  simp only [density, balance, moment, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp
  ring

/-- All radii and any central potential, including finite nuclear size. This is the
j = 1/2, even-parity virial identity for the radial magnetic response. -/
theorem Radial.magnetic_identity (h : Radial m E V P Q) (b : Regular P Q)
    (l : Localized P Q) : response m P Q = (2 / 3) * (1 + 2 * betaMean P Q) := by
  have hw := h.weight_pos b l
  have cb : ContinuousWithinAt (fun x => x * density P Q x) (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    simpa only [density, id_eq, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul
        ((b.leftP.pow 2).add (b.leftQ.pow 2))
  have h1 := (h.balance_int l).integrable.const_mul 2
  have h2 := (h.moment_int l).integrable.const_mul (4 * m)
  have t := integral_Ioi_of_hasDerivAt_of_tendsto cb (fun _ hr => h.flux hr)
    ((l.norm.integrable.add h1).sub h2) l.tail
  have h12 : IntegrableOn (fun r => density P Q r + 2 * balance P Q r) (Ioi 0) :=
    l.norm.integrable.add h1
  rw [integral_sub h12 h2,
    integral_add l.norm.integrable h1, integral_const_mul, integral_const_mul,
    zero_mul, sub_zero] at t
  unfold response betaMean
  unfold weight at hw ⊢
  field_simp
  linarith

/-- The point-Coulomb prediction, expressed as a dimensionless magnitude. -/
def diracG (a : ℝ) : ℝ := (2 / 3) * (1 + 2 * root a)

theorem Radial.floor_g (h : Radial m (m * root a) (point a) P Q)
    (b : Regular P Q) (l : Localized P Q) (hm : 0 < m) (ha : 0 < a) (hu : a < 1) :
    response m P Q = diracG a := by
  have hw := h.weight_pos b l
  have tq := (h.floor_rigidity b ha hu
    ((neg_lt_zero.mpr hm).trans (mul_pos hm (root_pos ha hu))) (point_bounds ha) le_rfl).2
  have hβ : betaMean P Q = root a := by
    rw [betaMean, div_eq_iff hw.ne', weight, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change balance P Q r = root a * density P Q r
    rw [balance, density, (tq r hr).1]
    linear_combination -P r ^ 2 * ratio_balance ha hu
  rw [h.magnetic_identity b l, hβ, diracG]

theorem constant_not_localized : ¬ Localized (fun _ => 1) (fun _ => 0) := by
  intro h
  have t : Tendsto (fun r : ℝ => r) atTop (𝓝 0) := by simpa [density] using h.tail
  exact not_tendsto_atTop_of_tendsto_nhds t tendsto_id

end Zitter.BoundElectron
