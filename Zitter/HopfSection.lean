/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.QuotientSymbol

/-!
# The closed-line data are holomorphic

Use only the smooth chart and the fact that the coordinate η/ξ
is its left inverse. Its derivative on the chart is the identity.
Collinearity therefore gives the Cauchy-Riemann equation for each
surviving scalar, with no assumptions about complex analyticity.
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

theorem chartWeight_smooth : ContDiff ℝ 2 chartWeight := by
  have h : ContDiff ℝ 2 (fun z : ℂ => 1 + ‖z‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact (h.sqrt (fun z => by positivity)).inv (fun z => by positivity)

theorem hopfChart_smooth (t : ℝ) : ContDiff ℝ 2 (hopfChart t) := by
  have w : ContDiff ℝ 2 (fun z : ℂ => (chartWeight z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp chartWeight_smooth
  have v := contDiff_id.mul w
  have r := Complex.reCLM.contDiff.comp v
  have h : ContDiff ℝ 2 (fun z : ℂ => (1 + (z * (chartWeight z : ℂ)).re)⁻¹) :=
    (contDiff_const.add r).inv (fun z => (hopf_projection_positive
      (Complex.ofReal_ne_zero.mpr (chartWeight_pos z).ne') (chartWeight_sphere z)).ne')
  unfold hopfChart hopfPoint
  simp only [div_eq_mul_inv]
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact (Complex.reCLM.contDiff.comp w).mul h
  · exact (Complex.imCLM.contDiff.comp w).mul h
  exact (Complex.imCLM.contDiff.comp v).mul h

theorem hopfChart_spatial (t : ℝ) (z u : ℂ) : fderiv ℝ (hopfChart t) z u 0 = 0 := by
  have d := (hopfChart_smooth t).differentiable (by decide) z
  have p := (hasFDerivAt_pi'.mp d.hasFDerivAt 0).unique
    (hasFDerivAt_const (𝕜 := ℝ) t z)
  exact DFunLike.congr_fun p u

theorem hopfChart_tangent (t : ℝ) (z u : ℂ) :
    fderiv ℝ hopfRatio (hopfChart t z) (fderiv ℝ (hopfChart t) z u) = u := by
  have d := (hopfChart_smooth t).differentiable (by decide) z
  have p := fderiv_comp z (hopfRatio_diff (hopfChart_off_axis t z)) d
  rw [show hopfRatio ∘ hopfChart t = id from funext (hopfRatio_chart t), fderiv_id] at p
  exact DFunLike.congr_fun p.symm u

/-- Restrict the scalar quotient to one representative of each closed
line. No value on the excluded axis enters this function. -/
def hopfSection (ψ : Spinor) (j : Fin 4) (k : ℕ) (t : ℝ) : ℂ → ℂ :=
  hopfQuotient ψ j k ∘ hopfChart t

theorem hopfSection_examples (t : ℝ) :
    hopfSection 0 0 1 t = 0 ∧ hopfSection (hopfMode [(0,1)] 0 1 1) 0 1 t = id := by
  constructor
  · funext z
    simp [hopfSection, hopfQuotient, hopfScalar_zero]
  rw [hopfSection, hopfQuotient_examples.1]
  exact funext (hopfRatio_chart t)

theorem hopfSection_entire
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (weight : g = 3 + 2 * k) (hj : j = 0 ∨ j = 2) :
    Differentiable ℂ (hopfSection ψ j k t) := by
  intro z
  have hx := hopfChart_off_axis t z
  have p := hopfQuotient_symbol hq hg hψ zero hi weight hj (hopfChart_time t z) hx
  have e := aligned_differentials p (hopfRatio_symbol hx)
    (hopfChart_spatial t z Complex.I) (hopfChart_spatial t z 1)
  rw [hopfChart_tangent, hopfChart_tangent, mul_one, mul_comm _ Complex.I] at e
  have d := hopfQuotient_diff hψ j k hx
  have a := (hopfChart_smooth t).differentiable (by decide) z
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨d.comp z a, ?_⟩
  rw [hopfSection, fderiv_comp z d a, smul_eq_mul]
  exact e

theorem hopfSection_lift
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (weight : g = 3 + 2 * k) (hj : j = 0 ∨ j = 2) (ht : x 0 = t) (hx : hopfU x ≠ 0) :
    hopfScalar ψ j x = hopfU x ^ k * hopfSection ψ j k t (hopfRatio x) := by
  obtain ⟨s,h⟩ := hopfChart_orbit hx ht
  have e := hopfQuotient_orbit hq hg hψ zero hi weight hj (hopfChart_time t (hopfRatio x))
    (hopfChart_off_axis _ _) s
  rw [h] at e
  rw [hopfSection, Function.comp_apply, ← e, hopfQuotient, mul_div_cancel₀ _ (pow_ne_zero _ hx)]

end Zitter.SelfField
