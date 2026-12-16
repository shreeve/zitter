/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinEnvelope
import Zitter.AxialMovie

/-!
# Net spin needs axial thickness

Apply the purely spatial inequality at a single time, or to an
arbitrarily evolving finite cloud whose axial time component
agrees at the two endpoints. The coordinate origin is arbitrary
and the weight is transverse-coordinate independent.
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

/-- A C¹ minimally coupled wave with momentarily steady axial time
component. In units of 1/(2|m|), X is its squared axial rms width
about d, and s the magnitude of net polarization per particle. -/
theorem snapshot_spin_width (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (hm : m ≠ 0) (ht : ∀ z, firstD (fun w => axialCurrent (ψ w) 0) 0 (slice t z) = 0)
    (hn : 0 < ∫ x, waveCurrent (ψ (slice t x)) 0) (j : Fin 3) (d : ℝ)
    (hx : Integrable (fun x => (2 * m * (x j - d)) ^ 2 * waveCurrent (ψ (slice t x)) 0)) :
    let N := ∫ x, waveCurrent (ψ (slice t x)) 0
    let s := |∫ x, axialCurrent (ψ (slice t x)) j.succ| / N
    let X := (∫ x, (2 * m * (x j - d)) ^ 2 * waveCurrent (ψ (slice t x)) 0) / N
    s ≤ 1 ∧ 2 * (s + (1 - s) * log (1 - s)) ≤ X ∧
      s^2 + (max (1 - X/2) 0)^2 ≤ 1 ∧ (X ≤ 1 → s < 0.81332) ∧ (s = 1 → 2 ≤ X) :=
  spin_width_bound (F := fun i x => axialCurrent (ψ (slice t x)) i.succ)
    (fun i => (smooth_axial 1 i.succ).comp (hψ.comp (smooth_slice t)))
    ((smooth_pseudo 1).continuous.comp (hψ.comp (smooth_slice t)).continuous)
    (fun _ _ => axial_le_density _ _) (fun _ => pseudo_le_density _)
    (mul_ne_zero two_ne_zero hm) (axial_slice eq hψ ht) hn j d hx

/-- The same constants hold with only an endpoint return of the
axial time component. All polarizations and widths are averaged
over spacetime with the actual number density. -/
theorem movie_spin_width (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (hm : m ≠ 0) (hT : 0 < T)
    (ret : ∀ x, axialCurrent (profile ψ (T, x)) 0 = axialCurrent (profile ψ (0, x)) 0)
    (hn : 0 < ∫ z, waveCurrent (profile ψ z) 0 ∂slab T) (j : Fin 3) (d : ℝ)
    (hx : Integrable (fun z => (2 * m * (z.2 j - d)) ^ 2 * waveCurrent (profile ψ z) 0)
      (slab T)) :
    let N := ∫ z, waveCurrent (profile ψ z) 0 ∂slab T
    let s := |∫ z, axialCurrent (profile ψ z) j.succ ∂slab T| / N
    let X := (∫ z, (2 * m * (z.2 j - d)) ^ 2 * waveCurrent (profile ψ z) 0 ∂slab T) / N
    s ≤ 1 ∧ 2 * (s + (1 - s) * log (1 - s)) ≤ X ∧
      s^2 + (max (1 - X/2) 0)^2 ≤ 1 ∧ (X ≤ 1 → s < 0.81332) ∧ (s = 1 → 2 ≤ X) := by
  let F (i : Fin 3) (x : Space) := ∫ t in Ioc 0 T, axialCurrent (profile ψ (t, x)) i.succ
  let P (x : Space) := ∫ t in Ioc 0 T, pseudoDensity (profile ψ (t, x))
  let ρ (x : Space) := ∫ t in Ioc 0 T, waveCurrent (profile ψ (t, x)) 0
  have hi := Integrable.of_integral_ne_zero hn.ne'
  have hf (i) : ContDiff ℝ 1 (F i) :=
    time_integrated_smooth ((smooth_axial 1 i.succ).comp (smooth_profile hψ)) T
  have hp : Continuous P :=
    (time_integrated_smooth ((smooth_pseudo 1).comp (smooth_profile hψ)) T).continuous
  have ir (x : Space) : IntegrableOn (fun t => waveCurrent (profile ψ (t, x)) 0) (Ioc 0 T) := by
    have c := ((current_continuous 0).comp (profile_continuous hψ.continuous)).comp
      (continuous_id.prodMk (continuous_const (y := x)))
    exact c.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have bf (i x) : |F i x| ≤ ρ x := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (ir x) (Eventually.of_forall fun _ => axial_le_density _ _)
  have bp (x) : |P x| ≤ ρ x := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (ir x) (Eventually.of_forall fun _ => pseudo_le_density _)
  have div (x) : ∑ i, pd (F i) i x = 2 * m * P x := by
    simpa only [ret, sub_self, sub_zero] using integrated_axial_divergence eq hψ hT.le x
  have ix : Integrable (fun x : Space => (2 * m * (x j - d)) ^ 2 * ρ x) := by
    have s := hx.integral_prod_right
    simp only [integral_const_mul] at s
    exact s
  rw [integral_prod_symm _ hi] at hn
  rw [slab_weight_pairing (w := fun x => (2 * m * (x j - d)) ^ 2)
    (F := fun z => waveCurrent (profile ψ z) 0) hx,
    integral_prod_symm _ hi, integral_prod_symm _ (axial_bulk hψ.continuous hi j.succ)]
  exact spin_width_bound hf hp bf bp (mul_ne_zero two_ne_zero hm) div hn j d ix

end Zitter.SelfField
