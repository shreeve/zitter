/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Rotating the energy contour with the Feynman sign

For a shifted one-loop denominator the positive real half-axis rotates
through the first quadrant. The imaginary part of the denominator stays
strictly positive throughout the closed rectangle. The two distant sides
go to zero even for the quadratic numerator of the vertex diagram.
-/

noncomputable section
namespace Zitter.Causal
open Complex Filter Topology Set MeasureTheory

/-- Even part of a quadratic numerator over three combined propagators.
Here B is the spatial momentum squared plus the mass offset. -/
def rational (a b : ℂ) (B ε : ℝ) (z : ℂ) :=
  (a + b*z^2) / (z^2 - B + ε*I)^3

/-- The +iε sign excludes poles throughout the integration rectangle. -/
theorem pole_free {ε : ℝ} (hε : 0 < ε) (B : ℝ) {z : ℂ}
    (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) : z^2 - B + ε*I ≠ 0 := by
  intro e
  have d := congrArg Complex.im e
  simp only [sq, add_im, sub_im, mul_im, ofReal_re, ofReal_im, zero_im, I_re, I_im] at d
  nlinarith

/-- Reversing the sign actually puts a zero in the first quadrant, at 2+i
for B=3 and ε=4. A constant numerator does not cancel this zero. -/
theorem opposite_pole : ∃ z : ℂ, 0 < z.re ∧ 0 < z.im ∧ z^2 - 3 - 4*I = 0 := by
  refine ⟨2+I, by norm_num, by norm_num, ?_⟩
  linear_combination I_sq

private theorem rectangle (a b : ℂ) (B : ℝ) {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    let f := rational a b B ε
    (∫ x : ℝ in 0..T, f x) = (∫ x : ℝ in 0..T, f (x + T*I)) -
      I * (∫ y : ℝ in 0..T, f (T + y*I)) + I * (∫ y : ℝ in 0..T, f (y*I)) := by
  have d := integral_boundary_rect_eq_zero_of_differentiableOn (rational a b B ε) 0
    (T + T*I) (by
      intro z hz
      simp only [mem_reProdIm, add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
        mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_re, zero_im, uIcc_of_le hT] at hz
      have ne := pow_ne_zero 3 (pole_free hε B (z := z) hz.1.1 hz.2.1)
      exact DifferentiableAt.differentiableWithinAt (by
        unfold rational
        fun_prop (disch := assumption)))
  simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero,
    mul_one, zero_add, add_zero, sub_zero, zero_re, zero_im, ofReal_zero, zero_mul,
    smul_eq_mul] at d
  dsimp only
  linear_combination d

private theorem far (a b : ℂ) (B ε : ℝ) {T : ℝ} (hT : 1 ≤ T)
    (h : 2 * ‖(B : ℂ) - ε * I‖ ≤ T ^ 2) (z : ℂ) (hz : T ≤ ‖z‖) :
    ‖rational a b B ε z‖ ≤ 8 * (‖a‖+‖b‖) / T^4 := by
  have p : 0 < T := by linarith
  have q := p.trans_le hz
  have r : 1 ≤ ‖z‖^2 := one_le_pow₀ (hT.trans hz)
  have u : ‖a + b*z^2‖ ≤ (‖a‖+‖b‖) * ‖z‖^2 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_pow, add_mul]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) r) le_rfl
  have v : ‖z‖^2 / 2 ≤ ‖z^2 - B + ε*I‖ := by
    rw [sub_add]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_pow]
    nlinarith
  unfold rational
  rw [norm_div, norm_pow]
  calc
    _ ≤ ((‖a‖+‖b‖)*‖z‖^2) / (‖z‖^2/2)^3 := div_le_div₀ (by positivity) u (by positivity)
      (pow_le_pow_left₀ (by positivity) v 3)
    _ = 8 * (‖a‖ + ‖b‖) / ‖z‖^4 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ p.le hz 4)

private theorem side_limit (a b : ℂ) (B ε : ℝ) (z : ℝ → ℝ → ℂ)
    (hz : ∀ T x, T ≤ ‖z T x‖) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in 0..T, rational a b B ε (z T x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have t : Tendsto (fun T : ℝ => 8*(‖a‖+‖b‖)/T^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).eventually
      (eventually_ge_atTop (2 * ‖(B : ℂ) - ε*I‖))] with T hT h
  have p : 0 < T := by linarith
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x _ => far a b B ε hT h _ (hz T x))).trans_eq
  rw [sub_zero, abs_of_pos p]
  field_simp

/-- The two sides at infinity vanish. The remaining factor i comes from
the orientation and differential on the imaginary axis. -/
theorem rotate (a b : ℂ) (B : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hi : IntegrableOn (fun y : ℝ => rational a b B ε (y*I)) (Ioi 0)) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in 0..T, rational a b B ε x) atTop
      (𝓝 (I * ∫ y : ℝ in Ioi 0, rational a b B ε (y*I))) := by
  have u := side_limit a b B ε (fun T x => x + T*I)
    (fun T x => by simpa using im_le_norm (x + T * I))
  have v := side_limit a b B ε (fun T x => T + x*I)
    (fun T x => by simpa using re_le_norm (T + x * I))
  have t := (u.sub (v.const_mul I)).add
    ((intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_mul I)
  simp only [mul_zero, sub_zero, zero_add, id_eq] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (rectangle a b B hε hT).symm

end Zitter.Causal
