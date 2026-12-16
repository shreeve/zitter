/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AlignedField

/-!
# Transverse constancy from Maxwell's equations

In a region free of transverse fields the cyclic identity makes
the longitudinal electric field constant along transverse lines.
Take the longitudinal derivative of the equality on a small
rectangle. This avoids a third derivative of the potential.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ : Spinor} {a : Pot} {q m s : ℝ} {x : Spacetime}

private theorem strength_line_at (ha : ContDiff ℝ 2 a) (z : Spacetime) (k i j : Fin 4)
    (r : ℝ) : HasDerivAt (fun u : ℝ => strength a i j (z + u • basis k))
      (dStrength a k i j (z + r • basis k)) r := by
  have h := (strength_line ha (z + r • basis k) k i j).comp_of_eq r
    ((hasDerivAt_id' r).sub_const r) (sub_self r).symm
  have l (u : ℝ) : z + r • basis k + (u - r) • basis k = z + u • basis k := by
    rw [sub_smul]
    abel
  simpa only [Function.comp_def, l, mul_one] using! h

private theorem strength_constant (ha : ContDiff ℝ 2 a) (k : Fin 4)
    (h : ∀ᶠ y in 𝓝 x, dStrength a k 3 0 y = 0) :
    ∀ᶠ r : ℝ in 𝓝 0, dStrength a 3 3 0 (x + r • basis k) = dStrength a 3 3 0 x := by
  have l : Tendsto (fun z : ℝ × ℝ => x + z.2 • basis 3 + z.1 • basis k)
      (𝓝 (0, 0)) (𝓝 x) := by
    simpa using (show Continuous (fun z : ℝ × ℝ => x + z.2 • basis 3 + z.1 • basis k)
      by fun_prop).tendsto (0, 0)
  have rect : {z : ℝ × ℝ | dStrength a k 3 0 (x + z.2 • basis 3 + z.1 • basis k) = 0}
      ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := l.eventually h
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp rect
  obtain ⟨b, c, h0, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  filter_upwards [isOpen_Ioo.mem_nhds h0] with r hr
  apply (strength_line ha (x + r • basis k) 3 3 0).unique
  apply (strength_line ha x 3 3 0).congr_of_eventuallyEq
  filter_upwards [hV] with t ht
  have d (u) (hu : u ∈ Ioo b c) :
      HasDerivAt (fun v : ℝ => strength a 3 0 (x + t • basis 3 + v • basis k)) 0 u := by
    have e := hUV (show (u, t) ∈ U ×ˢ V from ⟨sub hu, ht⟩)
    change dStrength a k 3 0 (x + t • basis 3 + u • basis k) = 0 at e
    rw [← e]
    exact strength_line_at ha _ _ _ _ _
  have e := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (d u hu).differentiableAt.differentiableWithinAt)
    (fun {_} hu => (d _ hu).deriv) hr h0
  change strength a 3 0 (x + r • basis k + t • basis 3) = strength a 3 0 (x + t • basis 3)
  rw [add_right_comm]
  simpa only [zero_smul, add_zero] using! e

private theorem derivative_zero (ha : ContDiff ℝ 2 a) (k : Fin 4) {i j : Fin 4}
    (h : ∀ᶠ y in 𝓝 x, strength a i j y = 0) : dStrength a k i j x = 0 := by
  have l : Tendsto (fun t : ℝ => x + t • basis k) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • basis k) by fun_prop).tendsto 0
  exact (strength_line ha x k i j).unique
    ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (l.eventually h))

private theorem electric_flat (ha : ContDiff ℝ 2 a) (k : Fin 4)
    (h₀ : ∀ᶠ y in 𝓝 x, strength a k 0 y = 0)
    (h₃ : ∀ᶠ y in 𝓝 x, strength a k 3 y = 0) : dStrength a k 3 0 x = 0 := by
  have u := derivative_zero ha 3 (i := 0) (j := k)
    (h₀.mono fun y hy => by rw [strength_swap a 0 k y, hy, neg_zero])
  have v := derivative_zero ha 0 (i := 3) (j := k)
    (h₃.mono fun y hy => by rw [strength_swap a 3 k y, hy, neg_zero])
  simpa only [u, v, add_zero] using strength_cyclic ha x k 3 0

private theorem axial_gauss (ha : ContDiff ℝ 2 a) (src : MaxwellSource q a ψ)
    (h₁ : ∀ᶠ y in 𝓝 x, strength a 1 0 y = 0)
    (h₂ : ∀ᶠ y in 𝓝 x, strength a 2 0 y = 0) :
    -dStrength a 3 3 0 x = q * waveCurrent (ψ x) 0 := by
  have e := src.divergence ha x 0
  have z : dStrength a 0 0 0 x = 0 := by rw [dStrength, sub_self]
  simpa [Fin.sum_univ_four, z, derivative_zero ha 1 h₁, derivative_zero ha 2 h₂, η] using e

/-- In the coupled system, wherever the density is nonzero and the spin
stays fully aligned in an open patch, the density is locally constant
along either transverse line. No falloff or time symmetry enters. -/
theorem aligned_density_flat (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hm : m ≠ 0) (hq : q ≠ 0)
    (hs : s = 1 ∨ s = -1)
    (h : ∀ᶠ y in 𝓝 x, axialCurrent (ψ y) 3 = s * waveCurrent (ψ y) 0)
    (hx : ψ x ≠ 0) {k : Fin 4} (hk : k = 1 ∨ k = 2) :
    ∀ᶠ r : ℝ in 𝓝 0, waveCurrent (ψ (x + r • basis k)) 0 = waveCurrent (ψ x) 0 := by
  have f := (h.eventually_nhds.and (hψ.continuous.continuousAt.eventually_ne hx)).mono
    fun _ hy => aligned_field_zero eq ha hψ hm hq hs hy.1 hy.2
  have e := f.eventually_nhds.mono fun _ hy =>
    axial_gauss ha src (hy.mono fun _ h => h.1.1) (hy.mono fun _ h => h.1.2)
  have d : ∀ᶠ y in 𝓝 x, dStrength a k 3 0 y = 0 := by
    filter_upwards [f.eventually_nhds] with y hy
    rcases hk with rfl | rfl
    · exact electric_flat ha 1 (hy.mono fun _ h => h.1.1) (hy.mono fun _ h => h.2.1)
    exact electric_flat ha 2 (hy.mono fun _ h => h.1.2) (hy.mono fun _ h => h.2.2)
  have l : Tendsto (fun r : ℝ => x + r • basis k) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun r : ℝ => x + r • basis k) by fun_prop).tendsto 0
  filter_upwards [strength_constant ha k d, l.eventually e] with r hr her
  apply mul_left_cancel₀ hq
  rw [← her, ← e.self_of_nhds, hr]

end Zitter.SelfField
