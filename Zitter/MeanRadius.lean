/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SliceMoment
import Zitter.MeanUncertainty

/-!
# The size of a wave over time

The center can be chosen afresh at each time. The bound concerns
the mean of the slice rms radii. A bound on the space-time second
moment implies the same estimate. No equation of motion is needed.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}


open Real
variable {R : ℝ}

private theorem reciprocal_tangent {j r w : ℝ} (hr : 0 < R)
    (hn : 0 ≤ r) (hw : 0 ≤ w) (h : 3 / 2 ≤ r * w) (le : r ≤ j) :
    3 / (2*R) + 3 / (2*R^2) * (R - j) ≤ w := by
  have l := h.trans (mul_le_mul_of_nonneg_right le hw)
  have p : 0 < j := lt_of_le_of_ne (hn.trans le) (by
    intro e
    rw [← e, zero_mul] at l
    norm_num at l)
  field_simp
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [sq_nonneg (j-R), mul_le_mul_of_nonneg_right l (sq_nonneg R)]

/-- Average of the rms radii over a slab. J is any integrable upper
bound. Centers need only exist almost everywhere, with no regularity
or speed requirement. The minimal coupling is in the definitions. -/
theorem mean_radius (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (hv : Integrable (actionDensity q a ψ) (slab P))
    (he : Integrable (fieldDensity a) (slab P)) (hr : 0 < R)
    {J : ℝ → ℝ} (ji : Integrable J (volume.restrict (Ioc 0 P)))
    (tube : ∀ᵐ t ∂volume.restrict (Ioc 0 P), ∃ y : Space,
      Integrable (fun x => radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ∧
      √(∫ x, radius3 (x - y) ^ 2 * waveCurrent (profile ψ (t, x)) 0) ≤ J t)
    (budget : (∫ t in Ioc 0 P, J t) ≤ P * R) :
    3 / 2 ≤ R * (√(32/27) * √((∫ z, actionDensity q a ψ z ∂slab P)/P) +
      √(256/27)*q^2 * ((∫ z, fieldDensity a z ∂slab P)/P)) := by
  rw [integral_prod _ hv, integral_prod _ he, ← div_le_iff₀' hr, div_div]
  refine average_cost hp (by positivity : 0 ≤ 3 / (2*R^2)) (sqrt_nonneg _)
    hv.integral_prod_left (fun _ => integral_nonneg fun _ => density_nonneg _)
    he.integral_prod_left ji budget ?_
  filter_upwards [tube, hv.prod_right_ae, he.prod_right_ae] with t cen ht fe
  obtain ⟨y, mi, le⟩ := cen
  have p := integral_nonneg (μ := volume) (fun x => radiation_nonneg a (slice t x))
  have hw : 0 ≤ ∫ x, fieldDensity a (t,x) := p
  exact reciprocal_tangent hr (sqrt_nonneg _) (add_nonneg (by positivity)
    (mul_nonneg (by positivity) hw)) (slice_moment ha hψ (charge t) ht fe mi) le

/-- A second-moment budget about a moving center over the entire
slab suffices. The center can move arbitrarily fast. -/
theorem slab_radius (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (hv : Integrable (actionDensity q a ψ) (slab P))
    (he : Integrable (fieldDensity a) (slab P)) (hr : 0 < R)
    {y : ℝ → Space}
    (mi : Integrable (fun z => radius3 (z.2 - y z.1) ^ 2 * waveCurrent (profile ψ z) 0) (slab P))
    (budget : (∫ z, radius3 (z.2 - y z.1) ^ 2 * waveCurrent (profile ψ z) 0 ∂slab P) ≤ P * R ^ 2) :
    3 / 2 ≤ R * (√(32/27) * √((∫ z, actionDensity q a ψ z ∂slab P)/P) +
      √(256/27)*q^2 * ((∫ z, fieldDensity a z ∂slab P)/P)) := by
  rw [integral_prod _ mi] at budget
  have n (t) := integral_nonneg (μ := volume) (fun x =>
    mul_nonneg (sq_nonneg (radius3 (x - y t))) (density_nonneg (profile ψ (t, x))))
  obtain ⟨i, h⟩ := time_sqrt hp mi.integral_prod_left n
  refine mean_radius ha hψ charge hp hv he hr i ?_ (h.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hr.le, (div_le_iff₀' hp).mpr budget⟩) hp.le))
  filter_upwards [mi.prod_right_ae] with t ht
  exact ⟨y t, ht, le_rfl⟩

end Zitter.SelfField
