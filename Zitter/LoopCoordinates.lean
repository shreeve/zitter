/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalParameters
import Zitter.WickTriangle

/-!
# Energy, space and Euclidean volume

The spatial variable is an ordinary three-component vector with product
Lebesgue measure. Combining it with a real energy variable preserves the
normalization of the four-dimensional Euclidean volume.
-/

noncomputable section
namespace Zitter.Causal
open MeasureTheory Vertex

abbrev Space := Fin 3 → ℝ

def four (t : ℝ) (q : Space) : Spacetime := ![t,q 0,q 1,q 2]
def space (p : Spacetime) : Space := fun j => p j.succ
def magnitude (q : Space) := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2
def point (t : ℝ) (q : Space) : FourSpace := WithLp.toLp 2 (four t q)

@[fun_prop] theorem four_cont : Continuous (Function.uncurry four) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [Function.uncurry, four] <;> fun_prop

@[fun_prop] theorem space_cont : Continuous space := by unfold space; fun_prop

@[fun_prop] theorem magnitude_cont : Continuous magnitude := by unfold magnitude; fun_prop

@[fun_prop] theorem point_cont : Continuous (Function.uncurry point) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp four_cont

theorem magnitude_nonneg (q : Space) : 0 ≤ magnitude q := by unfold magnitude; positivity

theorem four_sub (x : ℝ) (q : Space) (p : Spacetime) :
    four x q - p = four (x - p 0) (q - space p) := by
  funext i
  fin_cases i <;> rfl

theorem minkowski (x : ℝ) (q : Space) : Q (four x q) = x^2 - magnitude q := by
  simp only [four, Q_apply, magnitude, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem euclidean (x : ℝ) (q : Space) : ‖point x q‖^2 = x^2 + magnitude q := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [point, WithLp.ofLp_toLp, Fin.sum_univ_four, four, magnitude, Real.norm_eq_abs,
    sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private def split : Spacetime ≃ᵐ ℝ × Space := MeasurableEquiv.piFinSuccAbove
  (fun _ : Fin 4 => ℝ) 0

private theorem split_four (x : ℝ) (q : Space) : split.symm (x,q) = four x q := by
  apply split.injective
  rw [split.apply_symm_apply]
  refine Prod.ext rfl ?_
  funext i
  change q i = four x q ((0 : Fin 4).succAbove i)
  rw [Fin.zero_succAbove]
  fin_cases i <;> rfl

private theorem point_eq : Function.uncurry point = WithLp.toLp 2 ∘ split.symm := by
  funext u
  rw [Function.comp_apply, ← Prod.mk.eta (p := u), split_four]
  rfl

private theorem preserves : MeasurePreserving (Function.uncurry point)
    ((volume : Measure ℝ).prod (volume : Measure Space)) volume := by
  rw [point_eq, ← Measure.volume_eq_prod]
  exact (PiLp.volume_preserving_toLp (Fin 4)).comp
    (MeasurePreserving.symm split (volume_preserving_piFinSuccAbove _ 0))

theorem point_integrable {E : Type*} [NormedAddCommGroup E]
    {f : FourSpace → E} (hf : Integrable f) :
    Integrable (fun a : ℝ × Space => f (point a.1 a.2)) (volume.prod volume) :=
  (preserves.integrable_comp hf.aestronglyMeasurable).mpr hf

/-- Change variables with unit Jacobian, integrating energy first. -/
theorem point_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : FourSpace → E} (hf : Integrable f) :
    (∫ q : Space, ∫ t : ℝ, f (point t q)) = ∫ l : FourSpace, f l := by
  refine (integral_prod_symm _ (point_integrable hf)).symm.trans (preserves.integral_comp ?_ f)
  rw [point_eq]
  exact (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.measurableEmbedding.comp
    split.symm.measurableEmbedding

end Zitter.Causal
