/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialProjection
import Zitter.MovieDipole

/-!
# Spin, size, energy and speed on a return interval

For a normalized solution use the total momentum-density return
and the stress regularity of the virial theorem. No harmonic time
ansatz or sign of energy is assumed. The finite-frequency version
does not require an axial return or a finite second moment.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}
variable {T E : ℝ}

/-- Any continuous weight with a finite weighted second moment
probes the remainder in the coupled energy and speed estimate. -/
theorem recurrent_axial_projection (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hT : 0 < T)
    (ret : ∀ (i : Fin 3) x, totalStress q a ψ 0 i.succ T x = totalStress q a ψ 0 i.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    {w : ℝ × Space → ℝ} (cw : Continuous w)
    (hw : Integrable (fun z => w z ^ 2 * waveCurrent (profile ψ z) 0) (slab T)) :
    (2*m * (∫ z, w z * pseudoDensity (profile ψ z) ∂slab T))^2 ≤
      4 * (∫ z, w z ^ 2 * waveCurrent (profile ψ z) 0 ∂slab T) *
        (T * (m^2 - E^2) - m^2 * (∫ z, speedDensity (profile ψ z) ∂slab T)) := by
  have h := recurrent_split eq src ha hψ charge hd hT ret energy
  rw [h, add_sub_cancel_left]
  exact axial_projection hψ.continuous charge hT cw hw m E

/-- With bounded sine and cosine weights, spin and the two
endpoints test the energy gap even for a cloud of infinite rms size. -/
theorem recurrent_spin_sine (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hT : 0 < T)
    (ret : ∀ (i : Fin 3) x, totalStress q a ψ 0 i.succ T x = totalStress q a ψ 0 i.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (j : Fin 3) (k : ℝ) :
    let S := ∫ z, Real.cos (k*z.2 j) * axialCurrent (profile ψ z) j.succ ∂slab T
    let B := ∫ x, Real.sin (k*x j) * (axialCurrent (profile ψ (T, x)) 0 -
      axialCurrent (profile ψ (0, x)) 0)
    let X := ∫ z, Real.sin (k*z.2 j)^2 * waveCurrent (profile ψ z) 0 ∂slab T
    (k*S - B)^2 ≤ 4 * X *
      (T * (m^2 - E^2) - m^2 * (∫ z, speedDensity (profile ψ z) ∂slab T)) := by
  intro S B X
  have hi := (slab_charge hψ.continuous charge hT).1
  have i (t : ℝ) : Integrable (fun x => axialCurrent (profile ψ (t, x)) 0) := by
    apply axial_integrable hψ.continuous _ 0
    exact Integrable.of_integral_ne_zero (((profile_charge ψ t).trans (charge t)).trans_ne
      one_ne_zero)
  have e := movie_sine_balance eq (hψ.of_le (by decide)) hT.le hi ((i T).sub (i 0)) j k
  have cw : Continuous (fun z : ℝ × Space => Real.sin (k*z.2 j)) :=
    Real.continuous_sin.comp (continuous_const.mul ((continuous_apply j).comp continuous_snd))
  have hw : Integrable (fun z => Real.sin (k*z.2 j)^2 * waveCurrent (profile ψ z) 0)
      (slab T) := by
    apply hi.bdd_mul (cw.pow 2).aestronglyMeasurable (c := 1)
    filter_upwards with z
    rw [Real.norm_eq_abs, Pi.pow_apply, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have v := recurrent_axial_projection eq src ha hψ charge hd hT ret energy cw hw
  rw [eq_neg_of_add_eq_zero_left e, neg_sq] at v
  exact v

/-- At an axial return the unweighted net spin costs an explicit
amount of the same gap, about any fixed center d. This form also
covers a zero second moment without dividing by it. -/
theorem recurrent_spin_width (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hT : 0 < T)
    (ret : ∀ (i : Fin 3) x, totalStress q a ψ 0 i.succ T x = totalStress q a ψ 0 i.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (ax : ∀ x, axialCurrent (profile ψ (T, x)) 0 = axialCurrent (profile ψ (0, x)) 0)
    (j : Fin 3) (d : ℝ)
    (hw : Integrable (fun z => (z.2 j - d) ^ 2 * waveCurrent (profile ψ z) 0) (slab T)) :
    (∫ z, axialCurrent (profile ψ z) j.succ ∂slab T)^2 ≤
      4 * (∫ z, (z.2 j - d) ^ 2 * waveCurrent (profile ψ z) 0 ∂slab T) *
        (T * (m^2 - E^2) - m^2 * (∫ z, speedDensity (profile ψ z) ∂slab T)) := by
  have cw : Continuous (fun z : ℝ × Space => z.2 j - d) :=
    ((continuous_apply j).comp continuous_snd).sub continuous_const
  have i := pseudo_moment_integrable hψ.continuous charge hT cw hw
  have e := movie_axial_dipole eq (hψ.of_le (by decide)) hT.le
    (slab_charge hψ.continuous charge hT).1 ax j d i
  have v := recurrent_axial_projection eq src ha hψ charge hd hT ret energy cw hw
  rw [eq_neg_of_add_eq_zero_left e, neg_sq] at v
  exact v

end Zitter.SelfField
