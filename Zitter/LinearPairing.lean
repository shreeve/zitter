/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LinearWeights

/-!
# Orthogonality on the spatial slice

A half turn around the third axis changes the sign of the first
sphere coordinate and preserves the second. Averaging the integrand
over the two points removes the cross terms without any change
of radial variables.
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
private abbrev halfTurn (y : Space) : Space := fun i => if i = 2 then y i else -y i

private theorem halfTurn_measure : MeasurePreserving halfTurn volume volume := by
  let f (i : Fin 3) : ℝ → ℝ := if i = 2 then id else Neg.neg
  have hf (i : Fin 3) : MeasurePreserving (f i) volume volume := by
    unfold f
    split
    · exact MeasurePreserving.id _
    exact Measure.measurePreserving_neg _
  have e : halfTurn = fun y : Space => fun i => f i (y i) := by
    funext y i
    simp [halfTurn, f, ite_apply]
  rw [e, volume_pi]
  have h (i) : SigmaFinite ((volume : Measure ℝ).map (f i)) := by
    rw [(hf i).map_eq]
    infer_instance
  refine ⟨Measurable.of_eval (fun i => (hf i).measurable.comp (measurable_pi_apply i)), ?_⟩
  rw [Measure.pi_map_pi (f := f) (fun i => (hf i).measurable.aemeasurable)]
  simp only [(hf _).map_eq]

private theorem sphere_turn (t : ℝ) (y : Space) :
    hopfU (slice t (halfTurn y)) = -hopfU (slice t y) ∧
    hopfV (slice t (halfTurn y)) = hopfV (slice t y) ∧
    radialWeight 1 (halfTurn y) = radialWeight 1 y := by
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [hopfU, slice, halfTurn, lossDen, neg_div]
  · simp [hopfV, slice, halfTurn, lossDen]
  simp [radialWeight, radius3_sq, Fin.sum_univ_three, halfTurn]

private theorem halfTurn_average {f : Space → ℂ} (hf : Continuous f) (hi : Integrable f) :
    (∫ y, f y) = ∫ y, (f y + f (halfTurn y)) / 2 := by
  have k : Integrable (fun y => f (halfTurn y)) :=
    halfTurn_measure.integrable_comp_of_integrable hi
  have e := integral_map (μ := volume) halfTurn_measure.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [halfTurn_measure.map_eq] at e
  simp only [div_eq_mul_inv, integral_mul_const, integral_add hi k, ← e]
  ring

private theorem linear_integrable (a b c d : ℂ) (t : ℝ) :
    Integrable (fun y => star (hopfLinear a b (slice t y)) * hopfLinear c d (slice t y) *
      (radialWeight 1 y ^ 2 : ℝ)) := by
  have w (e f : ℂ) := (hopfLinear_smooth e f).continuous.comp (smooth_slice t).continuous
  have ha := (w a b).star.mul (w c d)
  have hc : Continuous (fun y => star (hopfLinear a b (slice t y)) *
      hopfLinear c d (slice t y) * (radialWeight 1 y ^ 2 : ℝ)) :=
    ha.mul (((radialWeight_smooth 1).continuous.pow 2).ofReal)
  obtain ⟨u,hu⟩ := hopfProduct_bounded [(a,b)]
  obtain ⟨v,hv⟩ := hopfProduct_bounded [(c,d)]
  simp only [hopfProduct_cons, hopfProduct_nil, mul_one] at hu hv
  have i : Integrable (fun y => radialWeight 1 y ^ 2) :=
    Integrable.of_integral_ne_zero (radial_weight_moments.1.trans_ne (by positivity))
  have bu : 0 ≤ u := (norm_nonneg _).trans (hu 0)
  apply (i.const_mul (u*v)).mono' hc.aestronglyMeasurable
  filter_upwards with y
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (radialWeight 1 y))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hu (slice t y)) (hv (slice t y)) (norm_nonneg _) bu) (sq_nonneg _)

/-- The restriction of the spatial pairing to linear factors is
diagonal with weights π²/3 and 2π²/3. -/
theorem hopf_linear_pairing (a b c d : ℂ) (t : ℝ) :
    (∫ y, star (hopfLinear a b (slice t y)) * hopfLinear c d (slice t y) *
      (radialWeight 1 y ^ 2 : ℝ)) =
        (π : ℂ)^2 / 3 * (star a * c + 2 * star b * d) := by
  let f (y : Space) := star (hopfLinear a b (slice t y)) * hopfLinear c d (slice t y) *
    (radialWeight 1 y ^ 2 : ℝ)
  let u (y : Space) := ‖hopfU (slice t y)‖ ^ 2 * radialWeight 1 y ^ 2
  let v (y : Space) := ‖hopfV (slice t y)‖ ^ 2 * radialWeight 1 y ^ 2
  have p (y) : (f y + f (halfTurn y)) / 2 =
      star a * c * (u y : ℂ) + star b * d * (v y : ℂ) := by
    obtain ⟨h,k,l⟩ := sphere_turn t y
    simp only [f, hopfLinear, h, k, l, u, v, star_add, star_mul', map_neg,
      Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      Complex.star_def]
    ring
  have w (e h : ℂ) := (hopfLinear_smooth e h).continuous.comp (smooth_slice t).continuous
  have hf : Continuous f := ((w a b).star.mul (w c d)).mul
    ((radialWeight_smooth 1).continuous.pow 2).ofReal
  have i : Integrable (fun y => star a * c * (u y : ℂ)) :=
    (hopfU_integrable t).ofReal.const_mul _
  have j : Integrable (fun y => star b * d * (v y : ℂ)) :=
    (hopfV_integrable t).ofReal.const_mul _
  rw [halfTurn_average hf (linear_integrable _ _ _ _ _)]
  simp only [p]
  rw [integral_add i j, integral_const_mul, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal]
  unfold u v
  rw [hopfU_weight, hopfV_weight]
  push_cast
  ring

end Zitter.SelfField
