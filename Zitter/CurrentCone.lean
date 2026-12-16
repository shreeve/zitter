/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TangentIsolation

/-!
# The departure from light speed depends only on the tangent

A kinematic result. For any differentiable spinor field the
current square is the sum of two squares, both vanishing at
a null event. Its leading quadratic coefficient along a path
therefore needs only first derivatives, even on a path
differentiable at just one point. No equation of motion is used.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

open Polynomial
variable {p p' : Polynomial ℂ}

variable {ω s b : ℝ} {n : ℕ}

variable {γ : ℝ → Spacetime}

theorem scalarDensity_diff : Differentiable ℝ scalarDensity := by
  have h (i : Fin 4) : Differentiable ℝ (fun u : Col => star (u i)) :=
    Complex.conjCLE.differentiable.comp (show Differentiable ℝ (fun v : Col => v i) by fun_prop)
  have a : Differentiable ℝ (fun u : Col => star u ⬝ᵥ CorrelationCircle.B.mulVec u) := by
    unfold Matrix.mulVec dotProduct
    refine Differentiable.fun_sum fun i _ => (h i).mul ?_
    fun_prop
  exact Complex.reCLM.differentiable.comp a

private theorem null_square_limit {f g w : ℝ → ℝ} {u v : ℝ}
    (hf : HasDerivAt f u s) (hg : HasDerivAt g v s)
    (hw : ContinuousAt w s) (hn : w s ≠ 0) (e : f s ^ 2 + g s ^ 2 = 0) :
    Tendsto (fun r => (w r)⁻¹ ^ 2 * (f r^2 + g r^2) / (r-s)^2) (𝓝[≠] s)
      (𝓝 ((w s)⁻¹ ^ 2 * (u^2+v^2))) := by
  have a : f s = 0 := by nlinarith [sq_nonneg (g s)]
  have b : g s = 0 := by nlinarith [sq_nonneg (f s)]
  have d := ((hw.inv₀ hn).tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))).pow 2
  refine (d.mul ((hf.tendsto_slope.pow 2).add (hg.tendsto_slope.pow 2))).congr' ?_
  filter_upwards with r
  simp only [Pi.inv_apply,slope_def_field,a,b,sub_zero,div_pow,← add_div,← mul_div_assoc]

theorem current_cone_limit {v : Spacetime} (hψ : DifferentiableAt ℝ ψ x) (n : NullAt ψ x)
    (s : ℝ) : ∃ L : ℝ, ∀ γ : ℝ → Spacetime, γ s = x → HasDerivAt γ v s →
      Tendsto (fun r => Q (currentRate (ψ (γ r))) / (r-s)^2) (𝓝[≠] s) (𝓝 L) := by
  let f := scalarDensity ∘ ψ
  let g := fun w => 2 * (sectorOverlap (ψ w)).im
  let w := fun r => waveCurrent (ψ r) 0
  have a : DifferentiableAt ℝ f x := scalarDensity_diff.differentiableAt.comp x hψ
  have b : DifferentiableAt ℝ g x :=
    (Complex.imCLM.differentiableAt.comp x
      ((sectorOverlap_smooth.differentiable (by decide) _).comp x hψ)).const_mul _
  have c : ContinuousAt w x := (smooth_current 0).continuous.continuousAt.comp hψ.continuousAt
  have k (r : Spacetime) : Q (waveCurrent (ψ r)) = f r ^ 2 + g r ^ 2 :=
    current_square _
  refine ⟨(w x)⁻¹ ^ 2 * ((fderiv ℝ f x v)^2 + (fderiv ℝ g x v)^2),fun γ e d => ?_⟩
  have u := a.hasFDerivAt.comp_hasDerivAt_of_eq s d e.symm
  have p := b.hasFDerivAt.comp_hasDerivAt_of_eq s d e.symm
  have i : ContinuousAt (w ∘ γ) s := (show ContinuousAt w (γ s) by rwa [e]).comp d.continuousAt
  have r := null_square_limit u p i (by rw [Function.comp_apply,e];exact n.1.ne')
    (by rw [Function.comp_apply, Function.comp_apply,e,← k]; exact n.2)
  simp only [Function.comp_apply,e] at r
  refine r.congr' ?_
  filter_upwards with l
  rw [currentRate, QuadraticMap.map_smul,smul_eq_mul,k,sq ((w (γ l))⁻¹)]

end Zitter.SelfField
