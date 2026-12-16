/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PauliVillars

/-!
# Moving the spatial origin under the parameter integral

The translation can depend on the Feynman parameters. Prove absolute
convergence before changing the order of integration or moving the origin.
-/

noncomputable section
namespace Zitter.Causal
open MeasureTheory Vertex Filter

def shifted (p k : Spacetime) (F : Param → FourSpace → ℂ) (u : Param) (q : Space) :=
  ∫ t, F u (point t (q - space (translation p k u)))

private theorem shifted_meas (p k : Spacetime) {F : Param → FourSpace → ℂ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (shifted p k F)) := by
  let J := fun a : Param × Space => fun t => F a.1 (point t (a.2 - space (translation p k a.1)))
  have j : Measurable (Function.uncurry J) := by
    apply hF.comp (f := fun a : (Param × Space) × ℝ =>
      (a.1.1, point a.2 (a.1.2 - space (translation p k a.1.1))))
    exact measurable_fst.fst.prodMk (point_cont.measurable.comp
      (measurable_snd.prodMk (by fun_prop)))
  exact (j.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

private theorem spatial_bound (p k : Spacetime) (F : Param → FourSpace → ℂ)
    (u : Param) (hf : Integrable (F u)) :
    Integrable (shifted p k F u) ∧
    (∫ q, ‖shifted p k F u q‖) ≤ ∫ l, ‖F u l‖ := by
  let g := fun q : Space => ∫ t, F u (point t q)
  have h := point_integrable hf
  have hg : Integrable g := h.integral_prod_right
  refine ⟨hg.comp_sub_right (space (translation p k u)), ?_⟩
  rw [show (fun q => ‖shifted p k F u q‖) =
      fun q => ‖g (q - space (translation p k u))‖ from rfl,
    integral_sub_right_eq_self (fun q => ‖g q‖), ← point_integral hf.norm]
  exact integral_mono hg.norm h.norm.integral_prod_right fun _ => norm_integral_le_integral_norm _

private theorem shifted_int (p k : Spacetime) {F : Param → FourSpace → ℂ}
    (hF : Measurable (Function.uncurry F))
    (h : Integrable (Function.uncurry F) (area.prod volume)) :
    Integrable (Function.uncurry (shifted p k F)) (area.prod volume) := by
  have hh := (shifted_meas p k hF).aestronglyMeasurable (μ := area.prod volume)
  apply (integrable_prod_iff hh).mpr
  constructor
  · filter_upwards [h.prod_right_ae] with u hu
    exact (spatial_bound p k F u hu).1
  · have i : StronglyMeasurable (Function.uncurry (fun u q => ‖shifted p k F u q‖)) :=
      (shifted_meas p k hF).stronglyMeasurable.norm
    refine h.norm.integral_prod_left.mono' i.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [h.prod_right_ae] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (spatial_bound p k F u hu).2

/-- Translating by the parameter-dependent shift and integrating out the
energy cannot increase the integral of the norm. -/
theorem spatial_norm (p k : Spacetime) {F : Param → FourSpace → ℂ}
    (hF : Measurable (Function.uncurry F))
    (h : Integrable (Function.uncurry F) (area.prod volume)) :
    (∫ q, ‖∫ u, shifted p k F u q ∂area‖) ≤
      ∫ a, ‖Function.uncurry F a‖ ∂area.prod volume := by
  have j := shifted_int p k hF h
  refine (integral_mono j.integral_prod_right.norm j.norm.integral_prod_right
    (fun q => norm_integral_le_integral_norm _)).trans ?_
  rw [← integral_prod_symm _ j.norm, integral_prod _ j.norm, integral_prod _ h.norm]
  apply integral_mono_ae j.norm.integral_prod_left h.norm.integral_prod_left
  filter_upwards [h.prod_right_ae] with u hu
  exact (spatial_bound p k F u hu).2

/-- Fubini with the shift depending on both parameters. The spatial
integral after performing energy and parameter integration is integrable. -/
theorem spatial_fubini (p k : Spacetime) {F : Param → FourSpace → ℂ}
    (hF : Measurable (Function.uncurry F))
    (h : Integrable (Function.uncurry F) (area.prod volume)) :
    Integrable (fun q => ∫ u, shifted p k F u q ∂area) ∧
    (∫ q, ∫ u, shifted p k F u q ∂area) = ∫ a, Function.uncurry F a ∂area.prod volume := by
  have j := shifted_int p k hF h
  refine ⟨j.integral_prod_right, ?_⟩
  rw [← integral_integral_swap j, integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with u hu
  exact (integral_sub_right_eq_self (fun q => ∫ t, F u (point t q))
    (space (translation p k u))).trans (point_integral hu)

end Zitter.Causal
