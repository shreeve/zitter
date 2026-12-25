/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundOrder

/-!
# The local scalar fraction decreases and the current increases
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- The local expectation of the Dirac beta matrix. -/
def fraction (P Q : ℝ → ℝ) (r : ℝ) : ℝ := balance P Q r / density P Q r

/-- The equatorial probability current with the radial volume factor included. -/
def flow (P Q : ℝ → ℝ) (r : ℝ) : ℝ := 2 * P r * Q r

variable {m E r s t : ℝ} {V P Q : ℝ → ℝ}

theorem fraction_scale (h : 0 < P r) (Q : ℝ → ℝ) :
    fraction P Q r * density P Q r = balance P Q r :=
  div_mul_cancel₀ _ (density_positive h Q).ne'

theorem speed_scale (h : 0 < P r) (Q : ℝ → ℝ) :
    speed P Q r * density P Q r = flow P Q r :=
  div_mul_cancel₀ _ (density_positive h Q).ne'

theorem flow_square (P Q : ℝ → ℝ) (r : ℝ) :
    flow P Q r ^ 2 + balance P Q r ^ 2 = density P Q r ^ 2 := by
  unfold flow balance density
  ring

theorem circle (p : 0 < P r) (Q : ℝ → ℝ) :
    speed P Q r ^ 2 + fraction P Q r ^ 2 = 1 := by
  have d := density_positive p Q
  change (flow P Q r / density P Q r) ^ 2 + _ = _
  rw [fraction, div_pow, div_pow, ← add_div, flow_square, div_self (by positivity)]

theorem flow_abs (P Q : ℝ → ℝ) (r : ℝ) : |flow P Q r| ≤ density P Q r := by
  rw [abs_le, flow, density]
  constructor <;> nlinarith [sq_nonneg (P r - Q r), sq_nonneg (P r + Q r)]

theorem balance_abs (P Q : ℝ → ℝ) (r : ℝ) : |balance P Q r| ≤ density P Q r := by
  rw [abs_le, balance, density]
  constructor <;> nlinarith

theorem Radial.lower_lt_upper (h : Radial m E V P Q) (b : Regular P Q) (v : Source V)
    (p : ∀ r, 0 < r → 0 < P r) (hE : 0 < E) (he : E < m) (hr : 0 < r) :
    0 ≤ Q r ∧ Q r < P r := by
  obtain ⟨ha, hu, e⟩ := matched_spec hE he
  rw [e] at h
  have t := h.ratio_bound b v p (hE.trans he) ha hu hr
  exact ⟨t.1, t.2.trans_lt (mul_lt_of_lt_one_left (p r hr) (ratio_lt_one ha hu))⟩

theorem fraction_order (p : ∀ r, 0 < r → 0 < P r) (q : ∀ r, 0 < r → 0 ≤ Q r)
    (ord : MonotoneOn (fun r => Q r / P r) (Ioi 0)) :
    AntitoneOn (fraction P Q) (Ioi 0) := by
  intro s hs t ht st
  have h := (div_le_div_iff₀ (p s hs) (p t ht)).mp (ord hs ht st)
  have k := pow_le_pow_left₀ (mul_nonneg (q s hs) (p t ht).le) h 2
  rw [fraction, fraction, div_le_div_iff₀ (density_positive (p t ht) Q)
    (density_positive (p s hs) Q)]
  unfold balance density
  nlinarith

/-- For positive spherical sources the small/large ratio and the fractional
azimuthal current increase with radius. The local scalar fraction decreases. -/
theorem Radial.flow_order (h : Radial m E V P Q) (b : Regular P Q)
    (v : Source V) (c : ConcaveOn ℝ (Ioi 0) (effective V))
    (p : ∀ r, 0 < r → 0 < P r) (hE : 0 < E) (he : E < m) :
    MonotoneOn (speed P Q) (Ioi 0) ∧ AntitoneOn (fraction P Q) (Ioi 0) := by
  have q := fun r hr => h.lower_lt_upper b v p hE he (r := r) hr
  have f := fraction_order p (fun r hr => (q r hr).1) (h.component_monotone b v c p hE he)
  refine ⟨?_, f⟩
  intro s hs t ht st
  have j := f hs ht st
  have r := q t ht
  have ft : 0 ≤ fraction P Q t :=
    div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ r.1 r.2.le 2)) (density_positive (p t ht) Q).le
  have pos := (h.speed_limit b v p hE he ht).1
  nlinarith [circle (p s hs) Q, circle (p t ht) Q, pow_le_pow_left₀ ft j 2]

theorem Radial.density_deriv (h : Radial m E V P Q) (hr : 0 < r) :
    HasDerivAt (density P Q) (2 * balance P Q r / r - 2 * m * flow P Q r) r := by
  refine (((h.upper r hr).pow 2).add ((h.lower r hr).pow 2)).congr_deriv ?_
  simp only [balance, flow, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem Radial.balance_cont (h : Radial m E V P Q) (hr : 0 < r) :
    ContinuousAt (balance P Q) r :=
  ((h.upper r hr).continuousAt.pow 2).sub ((h.lower r hr).continuousAt.pow 2)

theorem Radial.flow_cont (h : Radial m E V P Q) (hr : 0 < r) :
    ContinuousAt (flow P Q) r :=
  (continuousAt_const.mul (h.upper r hr).continuousAt).mul (h.lower r hr).continuousAt

theorem Radial.flow_int (h : Radial m E V P Q) (l : Localized P Q) :
    IntegrableOn (flow P Q) (Ioi 0) := by
  have c : ContinuousOn (flow P Q) (Ioi 0) := fun _ hr => (h.flow_cont hr).continuousWithinAt
  apply Integrable.mono' l.norm (c.aestronglyMeasurable measurableSet_Ioi)
  exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact flow_abs P Q t

end Zitter.BoundElectron
