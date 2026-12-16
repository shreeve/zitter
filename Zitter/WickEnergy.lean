/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.WickContour

/-!
# The causal energy integral

The whole-line integrals are absolutely convergent at fixed spatial
momentum and positive regulator. The odd part cancels on each full
line. The bounds are uniform in bounded shifts and mass offsets, so
one can subsequently justify the parameter exchange on the real axis.
-/

noncomputable section
namespace Zitter.Causal
open Complex Filter Topology Set MeasureTheory

/-- A common bound for three identical propagators at fixed spatial momentum. -/
theorem propagator_bound {x C K : ℝ} {A D : ℂ} (hC : 0 < C)
    (hA : ‖A‖ ≤ K * (1 + x ^ 2)) (hD : 1 + x ^ 2 ≤ C * ‖D‖) :
    ‖A / D^3‖ ≤ K * C^3 * (1+x^2)⁻¹ := by
  have u : 0 < 1 + x^2 := by positivity
  have hk : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg A).trans hA) u
  have h := (div_le_iff₀' hC).mpr hD
  rw [norm_div, norm_pow]
  calc
    _ ≤ K*(1+x^2) / ((1+x^2)/C)^3 :=
      div_le_div₀ (by positivity) hA (by positivity) (pow_le_pow_left₀ (by positivity) h 3)
    _ = K*C^3/(1+x^2)^2 := by field_simp
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) u (by nlinarith [sq_nonneg (x^2)])

/-- The energy shift L and the energy squared B may vary. -/
theorem real_bound {ε H : ℝ} (hε : 0 < ε) {L B : ℝ} (hH : 0 ≤ H) (h : L ^ 2 + B ≤ H) (x : ℝ) :
    1 + x^2 ≤ (2 + (1+2*H)/ε) * ‖((x-L : ℝ) : ℂ)^2 - B + ε*I‖ := by
  let d := ((x-L : ℝ) : ℂ)^2 - B + ε*I
  have a : (x-L)^2 - B ≤ ‖d‖ := by
    simpa [d, sq] using re_le_norm d
  have b : ε ≤ ‖d‖ := by simpa [d, sq] using im_le_norm d
  have he : 0 ≤ 1+2*H := by positivity
  rw [add_mul]
  refine le_trans (b := 2*‖d‖ + (1+2*H)) (by nlinarith [sq_nonneg (x-2*L)]) ?_
  apply add_le_add le_rfl
  simpa only [div_mul_cancel₀ _ hε.ne'] using
    (mul_le_mul_of_nonneg_left b (div_nonneg he hε.le))

theorem poly_estimate (a b c z : ℂ) :
    ‖a + b*z + c*z^2‖ ≤ (‖a‖+‖b‖+‖c‖) * (1 + ‖z‖^2) := by
  apply (norm_add_le _ _).trans
  rw [norm_mul c, norm_pow, add_mul, add_mul ‖a‖]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (by nlinarith))
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖ - 1)]) (norm_nonneg _))

/-- Euclidean and real energy integrability with the same quadratic numerator. -/
private theorem energy_int (a b c : ℂ) {ε B : ℝ}
    (z : ℝ → ℂ) (hz : Measurable z) (hn : ∀ x, ‖z x‖ = |x|)
    (hd : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1+x^2 ≤ C * ‖(z x)^2 - B + ε*I‖) :
    Integrable (fun x : ℝ => (a + b*z x + c*z x^2) / (z x^2 - B + ε*I)^3) := by
  obtain ⟨C,hC,h⟩ := hd
  refine (integrable_inv_one_add_sq.const_mul ((‖a‖+‖b‖+‖c‖)*C^3)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => propagator_bound hC ?_ (h x))
  simpa only [hn, sq_abs] using poly_estimate a b c (z x)

private theorem real_int (a b c : ℂ) {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    Integrable (fun x : ℝ => (a + b*x + c*(x : ℂ)^2) / ((x : ℂ)^2 - B + ε*I)^3) := by
  apply energy_int a b c (fun x => x) (by fun_prop) (by intro x; simp)
  exact ⟨2+(1+2*B)/ε, by positivity, fun x => by
    simpa using real_bound (B := B) (L := 0) hε hB.le (by simp) x⟩

private theorem imaginary_int (a b c : ℂ) {ε B : ℝ} (hB : 0 < B) :
    Integrable (fun x : ℝ => (a + b*(x*I) + c*(x*I)^2) / ((x*I)^2 - B + ε*I)^3) := by
  apply energy_int a b c (fun x => x*I) (by fun_prop) (by intro x; simp)
  refine ⟨1 + 1/B, by positivity, ?_⟩
  intro x
  have d : x^2+B ≤ ‖(x*I)^2 - (B : ℂ) + ε*I‖ := by
    apply le_trans _ (abs_re_le_norm _)
    simp only [mul_pow, I_sq, ← ofReal_pow, mul_neg, mul_one, add_re, sub_re, neg_re, ofReal_re,
      mul_re, ofReal_im, I_re, mul_zero, zero_mul, sub_zero, add_zero]
    exact le_trans (by linarith) (neg_le_abs _)
  apply le_trans _ (mul_le_mul_of_nonneg_left d (show 0 ≤ 1 + 1/B by positivity))
  field_simp
  nlinarith

private theorem split_integral {f : ℝ → ℂ} (hi : Integrable f) :
    (∫ x, f x) = ∫ x in Ioi (0 : ℝ), f x + f (-x) := by
  rw [integral_add hi.integrableOn hi.comp_neg.integrableOn, integral_comp_neg_Ioi,
    neg_zero, ← compl_Ioi, integral_add_compl measurableSet_Ioi hi]

theorem vertical_int {ε B : ℝ} (hB : 0 < B) (P : ℂ → ℂ)
    (hp : ∃ a b c : ℂ, ∀ z, P z = a + b * z + c * z ^ 2) :
    Integrable (fun y : ℝ => P (y*I) / ((y*I)^2 - B + ε*I)^3) := by
  obtain ⟨a,b,c,h⟩ := hp
  simp only [h]
  exact imaginary_int a b c hB

/-- Wick rotation for any polynomial numerator of degree at most two.
Both sides are ordinary Lebesgue integrals on the entire line. -/
theorem wick_energy {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) (P : ℂ → ℂ)
    (hp : ∃ a b c : ℂ, ∀ z, P z = a + b * z + c * z ^ 2) :
    (∫ x : ℝ, P x / ((x : ℂ)^2 - B + ε*I)^3) =
      I * ∫ y : ℝ, P (y*I) / ((y*I)^2 - B + ε*I)^3 := by
  obtain ⟨a,b,c,h⟩ := hp
  have r : Integrable (fun x : ℝ => rational a c B ε x) := by
    simpa only [rational, zero_mul, add_zero] using real_int a 0 c hε hB
  have j : Integrable (fun x : ℝ => rational a c B ε (x*I)) := by
    simpa only [rational, zero_mul, add_zero] using imaginary_int a 0 c (ε := ε) hB
  have u := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 r.integrableOn
    (tendsto_id : Tendsto id atTop atTop)) (rotate a c B hε j.integrableOn)
  have e (z : ℂ) :
      (a + b*z + c*z^2) / (z^2 - B + ε*I)^3 +
        (a + b*(-z) + c*(-z)^2) / ((-z)^2 - B + ε*I)^3 = 2 * rational a c B ε z := by
    unfold rational
    rw [neg_sq]
    ring
  simp only [h]
  rw [split_integral (real_int a b c hε hB),
    split_integral (imaginary_int a b c (ε := ε) hB)]
  simp only [ofReal_neg, neg_mul, e, integral_const_mul]
  rw [u]
  ring

end Zitter.Causal
