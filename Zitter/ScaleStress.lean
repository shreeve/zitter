/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScaleOrbit
import Zitter.TotalStress

/-!
# Dilation of stress, energy and momentum

Scale both fields, including the gauge term in the kinetic momentum.
Every component of both stress tensors acquires the same fourth
power. The Jacobian leaves exactly one power for the integrated
energy or momentum. No field equation or rest-frame condition is used.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {r : ℝ}

theorem smul_slice (r t : ℝ) (x : Space) : r • slice t x = slice (r*t) (r • x) := by
  funext i
  fin_cases i <;> simp [slice]

theorem dilate_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime → E} (h : ContDiff ℝ 2 f) (c r : ℝ) :
    ContDiff ℝ 2 (fun x : Spacetime => c • f (r • x)) :=
  (h.comp (contDiff_id.const_smul r)).const_smul c

theorem dilate_firstD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime → E} (h : Differentiable ℝ f) (c r : ℝ) (x : Spacetime) (i : Fin 4) :
    firstD (fun y : Spacetime => c • f (r • y)) i x =
      (c*r) • firstD f i (r • x) := by
  have d : Differentiable ℝ (fun y : Spacetime => c • f (r • y)) :=
    (h.comp (differentiable_id.const_smul r)).const_smul c
  exact (first_line d x i).unique (scale_partial c r (first_line h _ i))

theorem dilate_strength (ha : Differentiable ℝ a) (r : ℝ) (x : Spacetime) (i j : Fin 4) :
    strength (dilatePotential r a) i j x = r^2 * strength a i j (r • x) := by
  unfold dilatePotential
  simp only [strength, dilate_firstD ha, Pi.smul_apply, smul_eq_mul]
  ring

theorem dilate_radiation (ha : Differentiable ℝ a) (r : ℝ) (x : Spacetime) (i j : Fin 4) :
    radiationStress (dilatePotential r a) i j x = r^4 * radiationStress a i j (r • x) := by
  rw [radiationStress_homogeneous (dilate_strength ha r x), ← pow_mul]

theorem dilate_kinetic (hψ : Differentiable ℝ ψ) (q r : ℝ) (a : Pot) (x : Spacetime)
    (j : Fin 4) :
    kineticColumn q (dilatePotential r a) (dilateWave r ψ) j x =
      (r * Real.sqrt r * r) • kineticColumn q a ψ j (r • x) := by
  unfold kineticColumn dilateWave dilatePotential
  simp only [dilate_firstD hψ, Pi.smul_apply,
    smul_eq_mul, smul_sub]
  rw [smul_comm Complex.I, smul_smul, smul_smul]
  congr 2
  ring

theorem dilate_matter (hψ : Differentiable ℝ ψ) (hr : 0 < r) (q : ℝ) (a : Pot)
    (x : Spacetime) (i j : Fin 4) :
    matterStress q (dilatePotential r a) (dilateWave r ψ) i j x =
      r^4 * matterStress q a ψ i j (r • x) := by
  rw [matterStress, dilate_kinetic hψ, matterStress]
  simp only [dilateWave, star_smul, star_trivial, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, Complex.smul_re, smul_eq_mul]
  generalize (star (ψ (r • x)) ⬝ᵥ
    (currentMatrix i).mulVec (kineticColumn q a ψ j (r • x))).re = u
  linear_combination η j * r^3 * u * Real.sq_sqrt hr.le

theorem dilate_stress (ha : Differentiable ℝ a) (hψ : Differentiable ℝ ψ)
    (hr : 0 < r) (q t : ℝ) (x : Space) (i j : Fin 4) :
    totalStress q (dilatePotential r a) (dilateWave r ψ) i j t x =
      r^4 * totalStress q a ψ i j (r*t) (r • x) := by
  rw [totalStress, dilate_matter hψ hr, dilate_radiation ha, smul_slice, totalStress, mul_add]

/-- Transfer the integrability test along with the integral. In particular
a divergent integral cannot become a finite physical observable by dilation. -/
theorem dilate_integral {f g : Space → ℝ} {c : ℝ} (hr : 0 < r) (hc : c ≠ 0)
    (h : ∀ x, g x = r ^ 3 * c * f (r • x)) :
    (Integrable g ↔ Integrable f) ∧ (∫ x, g x) = c * ∫ x, f x := by
  rw [show g = fun x => r ^ 3 * c * f (r • x) from funext h]
  constructor
  · rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (mul_ne_zero
      (pow_ne_zero 3 hr.ne') hc)), integrable_comp_smul_iff volume f hr.ne']
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le),
    Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
  field_simp

/-- Includes both the signed total energy (00) and every component of
the integrated momentum density (0j). No stationarity is required. -/
theorem dilate_stress_integral (ha : Differentiable ℝ a) (hψ : Differentiable ℝ ψ)
    (hr : 0 < r) (q t : ℝ) (i j : Fin 4) :
    let T := totalStress q (dilatePotential r a) (dilateWave r ψ)
    (Integrable (T i j t) ↔ Integrable (totalStress q a ψ i j (r*t))) ∧
    (∫ x, T i j t x) = r * ∫ x, totalStress q a ψ i j (r*t) x := by
  apply dilate_integral hr hr.ne'
  intro x
  rw [dilate_stress ha hψ hr, ← pow_succ]

end Zitter.SelfField
