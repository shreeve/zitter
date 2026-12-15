/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GaussCharge

/-!
# A rigidity consequence of Gauss's law

Suppose div B = q²ρ. For a normalized nonnegative density, ρB
cannot be an integrable divergence-free field. Divide the flux
by 1+ρ to produce an integrable divergence of one sign. This
also treats nodes, without assuming strict positivity or bounded
charge density.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

variable {ρ : Space → ℝ} {B : Fin 3 → Space → ℝ} {q : ℝ}

private theorem derivative_product {f g : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (i : Fin 3) (x : Space) :
    pd (fun y => f y * g y) i x = pd f i x * g x + f x * pd g i x := by
  have d := ((hf.differentiable one_ne_zero x).hasFDerivAt).mul
    (hg.differentiable one_ne_zero x).hasFDerivAt
  unfold pd
  erw [d.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem flux_div (hr : ContDiff ℝ 1 ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hb : ∀ i, ContDiff ℝ 1 (B i))
    (gauss : ∀ x, ∑ i, pd (B i) i x = q ^ 2 * ρ x)
    (zero : ∀ x, ∑ i, pd (fun y => ρ y * B i y) i x = 0) (x : Space) :
    ∑ i, pd (fun y => ρ y * B i y / (1 + ρ y)) i x =
      q^2 * (ρ x / (1 + ρ x))^2 * ρ x := by
  have h : 0 < 1 + ρ x := by linarith [hn x]
  have d (i) : pd (fun y => ρ y * B i y / (1 + ρ y)) i x =
      (pd (fun y => ρ y * B i y) i x + ρ x ^ 2 * pd (B i) i x) / (1 + ρ x)^2 := by
    let j (z : ℝ) := (1 + z)⁻¹
    have hj : HasDerivAt j (-(1:ℝ)/(1 + ρ x)^2) (ρ x) :=
      ((hasDerivAt_id' (ρ x)).const_add 1).inv h.ne'
    have e := ((hr.mul (hb i)).differentiable one_ne_zero x).hasFDerivAt.mul
      (hj.comp_hasFDerivAt x (hr.differentiable one_ne_zero x).hasFDerivAt)
    have p := derivative_product hr (hb i) i x
    rw [p]
    simp only [div_eq_mul_inv]
    unfold pd at p ⊢
    erw [e.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, p, Function.comp_apply, j]
    field_simp
    ring
  simp only [d, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, zero, gauss]
  field_simp
  ring

/-- A spatial obstruction with no sign choice for q and no division
by the density. Only the weighted field must be integrable. -/
theorem gauss_rigidity (hq : q ≠ 0) (hr : ContDiff ℝ 1 ρ) (hn : ∀ x, 0 ≤ ρ x)
    (charge : (∫ x, ρ x) = 1) (hb : ∀ i, ContDiff ℝ 1 (B i))
    (gauss : ∀ x, ∑ i, pd (B i) i x = q ^ 2 * ρ x)
    (hi : ∀ i, Integrable (fun x => ρ x * B i x)) :
    ¬ ∀ x, ∑ i, pd (fun y => ρ y * B i y) i x = 0 := by
  intro zero
  let F (i : Fin 3) (x : Space) := ρ x * B i x / (1 + ρ x)
  let g (x : Space) := q^2 * (ρ x / (1 + ρ x))^2 * ρ x
  have h (x) : 1 ≤ 1 + ρ x := le_add_of_nonneg_right (hn x)
  have p (x) : 0 < 1 + ρ x := one_pos.trans_le (h x)
  have c : ContDiff ℝ 1 (fun x => 1 + ρ x) := contDiff_const.add hr
  have cf (i) : ContDiff ℝ 1 (F i) :=
    (hr.mul (hb i)).div c (fun x => (p x).ne')
  have fi (i) : Integrable (F i) := by
    apply (hi i).norm.mono' (cf i).continuous.aestronglyMeasurable
    filter_upwards with x
    unfold F
    rw [norm_div, Real.norm_of_nonneg (p x).le]
    exact div_le_self (norm_nonneg _) (h x)
  have ir := Integrable.of_integral_ne_zero (charge.trans_ne one_ne_zero)
  have cg : Continuous g := (continuous_const.mul
    ((hr.continuous.div c.continuous (fun x => (p x).ne')).pow 2)).mul hr.continuous
  have ng (x) : 0 ≤ g x := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hn x)
  have gi : Integrable g := by
    apply (ir.const_mul (q^2)).mono' cg.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (ng x)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (div_nonneg (hn x) (p x).le)
        ((div_le_one (p x)).mpr (le_add_of_nonneg_left one_pos.le)))) (hn x)
  have e := spatial_divergence_zero cf fi gi (flux_div hr hn hb gauss zero)
  have ae := (integral_eq_zero_iff_of_nonneg ng gi).mp e
  have z : ρ =ᵐ[volume] 0 := by
    filter_upwards [ae] with x hx
    change ρ x = 0
    change q^2 * (ρ x / (1 + ρ x))^2 * ρ x = 0 at hx
    simpa [hq, (p x).ne'] using hx
  simpa [charge] using integral_congr_ae z

end Zitter.SelfField
