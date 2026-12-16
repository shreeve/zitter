/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TripleGeometry

/-!
# Sharp error control with an external frequency bound

On the first half turn the error in mass times the sampling interval
is at most π/4 times the Euclidean discrepancy between the two pairs
of triples. The coefficient is attained by zero and a half turn.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {a b c d : ℂ}

open scoped RealInnerProductSpace

private theorem quarter_arc {z : ℝ} (hz : z ∈ Icc 0 (π / 2)) :
    16 * z^2 ≤ π^2 * (8 * sin (z/2)^2) := by
  let r := 2*z/π
  have hr : r ∈ Icc 0 1 := ⟨div_nonneg (mul_nonneg (by norm_num) hz.1) pi_pos.le,
    (div_le_iff₀ pi_pos).mpr (by linarith [hz.2])⟩
  have k : r*(√2/2) ≤ sin (z/2) := by
    have p := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩
      (show π/4 ∈ Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩)
      (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
    have e : r*(π/4) = z/2 := by unfold r; field_simp; ring
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, e, sin_pi_div_four] at p
    exact p
  have l : z * √2 ≤ π * sin (z/2) := by
    have e := mul_le_mul_of_nonneg_left k pi_pos.le
    rwa [show π * (r * (√2/2)) = z * √2 by unfold r; field_simp] at e
  have w := pow_le_pow_left₀ (mul_nonneg hz.1 (sqrt_nonneg _)) l 2
  rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_pow] at w
  linarith

/-- No shared phase, mixing or common spinor value is assumed.
Each candidate supplies the cosine law for its own signed readings. -/
theorem correlation_stability {χ : Spinor} {n τ : ℝ}
    (hm : m * τ ∈ Icc 0 (π / 2)) (hn : n * τ ∈ Icc 0 (π / 2))
    (p : ∀ t r, threeCorrelation ψ t r = cos (2 * m * (t - r)))
    (q : ∀ t r, threeCorrelation χ t r = cos (2 * n * (t - r))) :
    16 * ((m - n) * τ) ^ 2 ≤ π ^ 2 * (‖speedTriple ψ τ - speedTriple χ τ‖ ^ 2 +
      ‖speedTriple ψ 0 - speedTriple χ 0‖ ^ 2) := by
  have a := record_separation hm hn
    (p := speedTriple ψ τ) (q := speedTriple ψ 0)
    (u := speedTriple χ τ) (v := speedTriple χ 0)
    (by rw [← real_inner_self_eq_norm_sq, speedTriple_inner, p, sub_self, mul_zero, cos_zero])
    (by rw [← real_inner_self_eq_norm_sq, speedTriple_inner, p, sub_self, mul_zero, cos_zero])
    (by rw [← real_inner_self_eq_norm_sq, speedTriple_inner, q, sub_self, mul_zero, cos_zero])
    (by rw [← real_inner_self_eq_norm_sq, speedTriple_inner, q, sub_self, mul_zero, cos_zero])
    (by rw [speedTriple_inner, p, sub_zero, mul_assoc])
    (by rw [speedTriple_inner, q, sub_zero, mul_assoc])
  have b := quarter_arc (z := |m*τ-n*τ|) ⟨abs_nonneg _, abs_le.mpr
    ⟨by linarith [hm.1,hn.2], by linarith [hm.2,hn.1]⟩⟩
  rw [sub_mul]
  have k (z : ℝ) : sin (|z|/2)^2 = sin (z/2)^2 := by
    cases le_total 0 z with
    | inl h => rw [abs_of_nonneg h]
    | inr h => rw [abs_of_nonpos h, neg_div, sin_neg, neg_sq]
  rw [sq_abs, k] at b
  exact b.trans (mul_le_mul_of_nonneg_left a (sq_nonneg _))

theorem unitary_cross_correlation (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m n t : ℝ) :
    ⟪speedTriple (hopfMix m a b c d) t, speedTriple (hopfMix n a b c d) t⟫ =
      cos (2 * (m - n) * t) := by
  have aux (m t : ℝ) :
      speedTriple (hopfMix m a b c d) t = speedTriple (hopfMix 1 a b c d) (m*t) := by
    simp only [speedTriple, unitary_origin h, unitary_balance h, unitary_quadrature h,
      mul_one, mul_assoc]
  rw [aux m, aux n, speedTriple_inner, unitary_correlation h, mul_one, ← sub_mul, mul_assoc]

theorem stability_attained (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let ψ := hopfMix 0 a b c d
    let χ := hopfMix (π/2) a b c d
    16 * (π/2) ^ 2 = π ^ 2 * (‖speedTriple ψ 1 - speedTriple χ 1‖ ^ 2 +
      ‖speedTriple ψ 0 - speedTriple χ 0‖ ^ 2) := by
  dsimp only
  simp only [norm_sub_sq_real, speedTriple_unit h, unitary_cross_correlation h,
    zero_sub, mul_neg, mul_one, mul_zero, cos_zero, cos_neg,
    show 2 * (π/2) = π by ring, cos_pi]
  ring

end Zitter.SelfField
