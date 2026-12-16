/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LaplaceCylinder

/-!
# Translating each transverse section independently

An arbitrary continuous shift depending on height preserves
three-dimensional volume. This reduces mass, spin and width
to one-dimensional integrals even along the tilted part of a wave.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real



private abbrev Plane := Fin 2 → ℝ

private theorem shift_preserving {H : ℝ → ℝ} (h : Continuous H) :
    MeasurePreserving (fun p : Plane × ℝ => (p.1, p.2 - H (p.1 1)))
      (volume.prod volume) (volume.prod volume) := by
  apply (MeasurePreserving.id (volume : Measure Plane)).skew_product
    (g := fun a b => b - H (a 1))
  · exact (continuous_snd.sub (h.comp ((continuous_apply 1).comp continuous_fst))).measurable
  filter_upwards with a
  simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ)
    (-H (a 1))).map_eq

/-- The shift has no effect on the integral, including Lean's value
at a nonintegrable input. -/
theorem shift_cross_section {H : ℝ → ℝ} (h : Continuous H) (f : ℝ → ℝ) :
    (∫ x : Space, exp (-((x 0 - H (x 2)) ^ 2 + x 1 ^ 2)) * f (x 2)) =
      π * (∫ z, f z) := by
  let E : Space ≃ᵐ Plane × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans MeasurableEquiv.prodComm
  have ep : MeasurePreserving E volume (volume.prod volume) :=
    Measure.measurePreserving_swap.comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  let T (p : Plane × ℝ) := (p.1, p.2 - H (p.1 1))
  have em : MeasurableEmbedding T := by
    have c : Continuous T := continuous_fst.prodMk
      (continuous_snd.sub (h.comp ((continuous_apply 1).comp continuous_fst)))
    apply c.measurableEmbedding
    rintro ⟨a,b⟩ ⟨d,e⟩ h
    simp only [T, Prod.mk.injEq] at h
    obtain ⟨rfl, hp⟩ := h
    rw [sub_left_inj.mp hp]
  let F (p : Plane × ℝ) := exp (-(p.2 ^ 2 + p.1 0 ^ 2)) * f (p.1 1)
  calc
    _ = ∫ p, F (T p) ∂volume.prod volume := ep.integral_comp' (fun p => F (T p))
    _ = ∫ p, F p ∂volume.prod volume := (shift_preserving h).integral_comp em F
    _ = ∫ x : Space, exp (-(x 0 ^ 2 + x 1 ^ 2)) * f (x 2) := (ep.integral_comp' F).symm
    _ = _ := gaussian_cross_section f

/-- No integrability loophole for a transverse Gaussian over a
nonnegative axis with positive integral. -/
theorem shift_cross_section_positive {H : ℝ → ℝ} (h : Continuous H)
    {f : ℝ → ℝ} (hf : 0 < ∫ z, f z) :
    Integrable (fun x : Space => exp (-((x 0 - H (x 2)) ^ 2 + x 1 ^ 2)) * f (x 2)) :=
  Integrable.of_integral_ne_zero ((shift_cross_section h f).trans_ne
    (mul_pos pi_pos hf).ne')

end Zitter.SelfField
