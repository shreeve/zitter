/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialTransport

/-!
# Endpoint correction and readings from finite movies

Use the spatial divergence of the time integral of the axial
current. The only endpoint datum needed is the change of its
time component. A return of that one observable permits the
same ratio as a still snapshot, using time-integrated data.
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

theorem slab_weight_pairing {w : Space → ℝ} {F : ℝ × Space → ℝ}
    (hi : Integrable (fun z => w z.2 * F z) (slab T)) :
    (∫ z, w z.2 * F z ∂slab T) = ∫ x, w x * (∫ t in Ioc 0 T, F (t, x)) := by
  rw [integral_prod_symm _ hi]
  simp only [integral_const_mul]

private theorem trig_pair {w : Space → ℝ} {F : ℝ × Space → ℝ}
    (hi : Integrable F (slab T)) (hc : Continuous w) (hb : ∀ x, |w x| ≤ 1) :
    (∫ z, w z.2 * F z ∂slab T) = ∫ x, w x * (∫ t in Ioc 0 T, F (t, x)) :=
  slab_weight_pairing (hi.bdd_mul (hc.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun z => hb z.2))

/-- Any finite movie. The two endpoint terms may be combined before
integrating. A change in the axial time component cannot be discarded. -/
theorem movie_sine_balance (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (hT : 0 ≤ T) (hi : Integrable (fun z => waveCurrent (profile ψ z) 0) (slab T))
    (hb : Integrable (fun x =>
      axialCurrent (profile ψ (T, x)) 0 - axialCurrent (profile ψ (0, x)) 0))
    (j : Fin 3) (k : ℝ) :
    2 * m * (∫ z, Real.sin (k*z.2 j) * pseudoDensity (profile ψ z) ∂slab T) +
      (k * (∫ z, Real.cos (k*z.2 j) * axialCurrent (profile ψ z) j.succ ∂slab T) -
        ∫ x, Real.sin (k*x j) * (axialCurrent (profile ψ (T, x)) 0 -
          axialCurrent (profile ψ (0, x)) 0)) = 0 := by
  let F (i : Fin 3) (x : Space) := ∫ t in Ioc 0 T, axialCurrent (profile ψ (t, x)) i.succ
  have a (i) : ContDiff ℝ 1 (F i) :=
    time_integrated_smooth ((smooth_axial 1 i.succ).comp (smooth_profile hψ)) T
  have h (i) : Integrable (F i) := (axial_bulk hψ.continuous hi i.succ).integral_prod_right
  have p := pseudo_bulk hψ.continuous hi
  have e := sine_divergence a h ((p.integral_prod_right.const_mul (2*m)).sub hb)
    (integrated_axial_divergence eq hψ hT) j k
  have u : Continuous (fun x : Space => Real.sin (k*x j)) :=
    Real.continuous_sin.comp (continuous_const.mul (continuous_apply j))
  have v : Continuous (fun x : Space => Real.cos (k*x j)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_apply j))
  have b (x : Space) : |Real.sin (k*x j)| ≤ 1 := Real.abs_sin_le_one _
  simp only [Pi.sub_apply, mul_sub _ (2*m*_), mul_left_comm (Real.sin _) (2*m)] at e
  rw [integral_sub ((bounded_weight_integrable p.integral_prod_right u b).const_mul _)
    (bounded_weight_integrable hb u b), integral_const_mul] at e
  rw [trig_pair p u b, trig_pair (axial_bulk hψ.continuous hi j.succ) v
    (fun _ => Real.abs_cos_le_one _)]
  rw [← add_sub_assoc, add_sub_right_comm]
  exact e

/-- The wave, potential, spin and vector current need not return.
Return only the axial time component and have nonzero integrated spin. -/
theorem polarized_movie_mass (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (hT : 0 < T) (hi : Integrable (fun z => waveCurrent (profile ψ z) 0) (slab T))
    (ret : ∀ x, axialCurrent (profile ψ (T, x)) 0 = axialCurrent (profile ψ (0, x)) 0)
    (j : Fin 3) (spin : (∫ z, axialCurrent (profile ψ z) j.succ ∂slab T) ≠ 0) :
    ∀ᶠ k : ℝ in 𝓝[≠] 0,
      let p := ∫ z, Real.sin (k*z.2 j) * pseudoDensity (profile ψ z) ∂slab T
      let s := k * (∫ z, Real.cos (k*z.2 j) * axialCurrent (profile ψ z) j.succ ∂slab T)
      m ≠ 0 ∧ p ≠ 0 ∧ axialRatio s p = some m := by
  have i := axial_bulk hψ.continuous hi j.succ
  have c := cosine_integral_continuous i.integral_prod_right j
  rw [integral_prod_symm _ i] at spin
  have nz : (∫ x, Real.cos (0*x j) *
      (∫ t in Ioc 0 T, axialCurrent (profile ψ (t, x)) j.succ)) ≠ 0 := by simpa using spin
  filter_upwards [self_mem_nhdsWithin,
    (c.continuousAt.eventually_ne nz).filter_mono nhdsWithin_le_nhds] with k hk hn
  have e := movie_sine_balance eq hψ hT.le hi (by simp [ret]) j k
  simp only [ret, sub_self, mul_zero, integral_zero, sub_zero] at e
  apply axialRatio_forced e
  apply mul_ne_zero hk
  rw [trig_pair (w := fun x => Real.cos (k*x j)) i
    (Real.continuous_cos.comp (continuous_const.mul (continuous_apply j)))
    (fun _ => Real.abs_cos_le_one _)]
  exact hn

/-- At zero spatial frequency the unweighted volume integral alone
determines the change in total axial charge. -/
theorem axial_charge_change (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (hT : 0 ≤ T) (hi : Integrable (fun z => waveCurrent (profile ψ z) 0) (slab T))
    (hb : Integrable (fun x =>
      axialCurrent (profile ψ (T, x)) 0 - axialCurrent (profile ψ (0, x)) 0)) :
    2 * m * (∫ z, pseudoDensity (profile ψ z) ∂slab T) =
      ∫ x, axialCurrent (profile ψ (T, x)) 0 - axialCurrent (profile ψ (0, x)) 0 := by
  have p := pseudo_bulk hψ.continuous hi
  have h := spatial_divergence_zero
    (F := fun i x => ∫ t in Ioc 0 T, axialCurrent (profile ψ (t, x)) i.succ)
    (fun i => time_integrated_smooth ((smooth_axial 1 i.succ).comp (smooth_profile hψ)) T)
    (fun i => (axial_bulk hψ.continuous hi i.succ).integral_prod_right)
    ((p.integral_prod_right.const_mul (2*m)).sub hb) (integrated_axial_divergence eq hψ hT)
  rw [integral_prod_symm _ p]
  simp only [Pi.sub_apply] at h
  rw [integral_sub (p.integral_prod_right.const_mul _) hb, integral_const_mul] at h
  exact sub_eq_zero.mp h

end Zitter.SelfField
