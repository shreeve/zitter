/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ThreeLines

/-!
# A density estimate for magnetic kinetic energy

For compact spatial densities of mass at most one, bound ∫ρ² by the
cube of the rms covariant momentum. Use the fundamental theorem on
both halves of each line, then the grid-lines inequality in dimension
three. The constants are elementary and need no best Sobolev constant.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real Function
open scoped ENNReal

/-- Integrated Cauchy–Schwarz in squared form, also when either
nonnegative factor vanishes. -/
theorem integral_sq_of_pointwise {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g u : X → ℝ} (hi : Integrable f μ) (hj : Integrable g μ) (hk : Integrable u μ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (h : ∀ x, u x ^ 2 ≤ f x * g x) :
    (∫ x, u x ∂μ)^2 ≤ (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have pos (r : ℝ) : 0 ≤ (∫ x, f x ∂μ) * (r*r) + (2 * ∫ x, u x ∂μ)*r + ∫ x, g x ∂μ := by
    erw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (hi.mul_const _) ((hk.const_mul _).mul_const _),
      ← integral_add ((hi.mul_const _).add ((hk.const_mul _).mul_const _)) hj]
    apply integral_nonneg
    intro x
    change 0 ≤ f x * (r*r) + 2*u x*r + g x
    rcases (hf x).eq_or_lt with e | p
    · have w : u x = 0 := by nlinarith only [h x, show f x * g x = 0 by rw [← e, zero_mul]]
      simpa only [w, ← e, mul_zero, zero_mul, add_zero, zero_add] using hg x
    apply nonneg_of_mul_nonneg_right _ p
    nlinarith only [h x, sq_nonneg (f x*r+u x)]
  have d := discrim_le_zero pos
  unfold discrim at d
  linarith only [d]

private theorem both_sides {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f)
    (hg : Continuous g) (cg : HasCompactSupport g)
    (h : ∀ x, |deriv f x| ≤ 2 * g x) (b : ℝ) :
    f b ≤ ∫ t, g t := by
  have i : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport cf.deriv
  have j : Integrable g := hg.integrable_of_hasCompactSupport cg
  have le := integral_mono (i.integrableOn (s := Iic b))
    ((j.const_mul 2).integrableOn) fun x => (abs_le.mp (h x)).2
  have ge := integral_mono (((j.const_mul 2).neg).integrableOn (s := Ioi b))
    i.integrableOn fun x => (abs_le.mp (h x)).1
  rw [HasCompactSupport.integral_Iic_deriv_eq hf cf, integral_const_mul] at le
  erw [HasCompactSupport.integral_Ioi_deriv_eq hf cf, integral_neg, integral_const_mul] at ge
  rw [← integral_add_compl measurableSet_Iic j (s := Iic b), compl_Iic]
  linarith only [le, ge]

private theorem line_estimate {ρ g : Space → ℝ}
    (hc : ContDiff ℝ 1 ρ) (cp : HasCompactSupport ρ)
    (hg : Continuous g) (cg : HasCompactSupport g)
    (nonneg : ∀ x, 0 ≤ g x)
    (x : Space) (i : Fin 3)
    (dom : ∀ y, |pd (fun w => ρ w ^ 2) i y| ≤ 2 * g y) :
    ENNReal.ofReal (ρ x ^ 2) ≤ ∫⁻ t, ENNReal.ofReal (g (update x i t)) := by
  let f (x) := ρ x ^ 2
  have hf : ContDiff ℝ 1 f := hc.pow _
  have hcp : HasCompactSupport f := by simp only [f, sq]; exact cp.mul_right
  have d : ContDiff ℝ 1 (update x i) := by convert contDiff_update 1 x i
  have h (t : ℝ) : |deriv (f ∘ update x i) t| ≤ 2 * (g ∘ update x i) t := by
    rw [fderiv_comp_deriv _ (hf.differentiable one_ne_zero).differentiableAt
      (hasDerivAt_update x i t).differentiableAt, deriv_update]
    exact dom _
  have ce := isClosedEmbedding_update x i
  have j := both_sides (hf.comp d) (hcp.comp_isClosedEmbedding ce)
    (hg.comp d.continuous) (cg.comp_isClosedEmbedding ce) h (x i)
  rw [comp_apply, update_eq_self] at j
  have hi : Integrable (g ∘ update x i) :=
    (hg.comp d.continuous).integrable_of_hasCompactSupport (cg.comp_isClosedEmbedding ce)
  erw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => nonneg _)]
  exact ENNReal.ofReal_le_ofReal j


private theorem grid_estimate {ρ : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hc : ContDiff ℝ 1 ρ) (cp : HasCompactSupport ρ)
    (hg : ∀ i, Continuous (g i)) (cg : ∀ i, HasCompactSupport (g i))
    (nn : ∀ x, 0 ≤ ρ x) (ng : ∀ i x, 0 ≤ g i x)
    (dom : ∀ i x, |pd (fun y => ρ y ^ 2) i x| ≤ 2 * g i x) :
    (∫ x, ρ x ^ 3)^2 ≤ ((∫ x, ∑ i, g i x) / 3)^3 := by
  have h := perpendicular_lines (u := fun x => ENNReal.ofReal (ρ x ^ 3))
    (g := fun i x => ENNReal.ofReal (g i x)) (hc.continuous.pow _).measurable.ennreal_ofReal
    (fun i => (hg i).measurable.ennreal_ofReal) (fun x => by
      have e : ENNReal.ofReal (ρ x ^ 3) =
          ∏ _i : Fin 3, (ENNReal.ofReal (ρ x ^ 2)) ^ ((1:ℝ)/2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (nn x),
          ENNReal.ofReal_pow (nn x), ← ENNReal.rpow_natCast_mul]
        norm_num
      rw [e]
      exact Finset.prod_le_prod fun i _ => ENNReal.rpow_le_rpow
        (line_estimate hc cp (hg i) (cg i) (ng i) x i (dom i)) (by norm_num))
  have ii : Integrable (fun x => ρ x ^ 3) :=
    (hc.continuous.pow _).integrable_of_hasCompactSupport
      (by simp only [pow_succ]; exact cp.mul_left)
  have ig (i) : Integrable (g i) := (hg i).integrable_of_hasCompactSupport (cg i)
  have fin (i) := ofReal_integral_eq_lintegral_ofReal (ig i) (Eventually.of_forall (ng i))
  have pos (i) := integral_nonneg (μ := volume) (ng i)
  simp_rw [← ofReal_integral_eq_lintegral_ofReal ii
    (Eventually.of_forall fun x => pow_nonneg (nn x) _), ← fin] at h
  rw [← ENNReal.ofReal_pow (integral_nonneg (fun x => pow_nonneg (nn x) _)),
    Fin.prod_univ_three, ← ENNReal.ofReal_mul (pos _),
    ← ENNReal.ofReal_mul (mul_nonneg (pos _) (pos _)),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (pos _) (pos _)) (pos _))] at h
  apply h.trans
  rw [integral_finsetSum _ (fun i _ => ig i), Fin.sum_univ_three]
  have m := Real.geom_mean_le_arith_mean3_weighted
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 1/3)
    (pos 0) (pos 1) (pos 2) (by norm_num)
  have e (z : ℝ) (hz : 0 ≤ z) : (z ^ ((1:ℝ)/3)) ^ 3 = z := by
    rw [← Real.rpow_mul_natCast hz]
    norm_num
  have a := pow_le_pow_left₀ (by have := pos 0; have := pos 1; have := pos 2; positivity) m 3
  rw [mul_pow, mul_pow, e _ (pos 0), e _ (pos 1), e _ (pos 2)] at a
  linarith only [a]

/-- Summing the squared directional derivatives before estimating
the density gives a factor of 27 in the squared bound. -/
theorem density_sobolev_sum {ρ d : Space → ℝ}
    (hc : ContDiff ℝ 1 ρ) (cp : HasCompactSupport ρ) (hi : Integrable d)
    (nn : ∀ x, 0 ≤ ρ x) (nd : ∀ x, 0 ≤ d x) (mass : (∫ x, ρ x) ≤ 1)
    (grad : ∀ x, ∑ i, pd ρ i x ^ 2 ≤ 4 * ρ x * d x) :
    (∫ x, ρ x ^ 2)^2 ≤ 64/27 * (∫ x, d x)^3 := by
  let g (i : Fin 3) (x : Space) := ρ x * |pd ρ i x|
  have hg (i) : Continuous (g i) := hc.continuous.mul (continuous_pd hc i).abs
  have cg (i) : HasCompactSupport (g i) := cp.mul_right
  have ng (i x) : 0 ≤ g i x := mul_nonneg (nn x) (abs_nonneg _)
  have dom (i x) : |pd (fun y => ρ y ^ 2) i x| ≤ 2 * g i x := by
    have e : pd (fun y => ρ y ^ 2) i x = 2*ρ x * pd ρ i x := by
      unfold pd
      simp only [sq]
      erw [(((hc.differentiable one_ne_zero x).hasFDerivAt).mul
        (hc.differentiable one_ne_zero x).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (nn x)), mul_assoc]
  have g2 (x) : (∑ i, g i x) ^ 2 ≤ 12 * ρ x ^ 3 * d x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 => ρ x)
      (fun i => |pd ρ i x|)
    simp only [sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    apply h.trans
    linarith only [mul_le_mul_of_nonneg_left (grad x) (sq_nonneg (ρ x))]
  have i₂ : Integrable (fun x => ρ x ^ 2) :=
    (hc.continuous.pow _).integrable_of_hasCompactSupport (by simp only [sq]; exact cp.mul_left)
  have i₃ : Integrable (fun x => ρ x ^ 3) := (hc.continuous.pow _).integrable_of_hasCompactSupport
    (by simp only [pow_succ]; exact cp.mul_left)
  have i₁ : Integrable ρ := hc.continuous.integrable_of_hasCompactSupport cp
  have ig : Integrable (fun x => ∑ i, g i x) := integrable_finsetSum _ (fun i _ =>
    (hg i).integrable_of_hasCompactSupport (cg i))
  have interp := integral_sq_of_pointwise i₁ i₃ i₂ nn (fun x => pow_nonneg (nn x) _)
    (fun x => le_of_eq (by ring))
  have p₃ : 0 ≤ ∫ x, ρ x ^ 3 := integral_nonneg fun x => pow_nonneg (nn x) _
  apply (interp.trans (mul_le_of_le_one_left p₃ mass)).trans
  have c := integral_sq_of_pointwise (i₃.const_mul 12) hi ig
    (fun x => mul_nonneg (by norm_num) (pow_nonneg (nn x) _)) nd g2
  rw [integral_const_mul (12:ℝ)] at c
  have a := grid_estimate hc cp hg cg nn ng dom
  rcases p₃.eq_or_lt with z | p
  · rw [← z]
    have h := integral_nonneg (μ := volume) nd
    positivity
  apply (mul_le_mul_iff_right₀ (pow_pos p 3)).mp
  linarith only [pow_le_pow_left₀ (sq_nonneg _) a 2,
    pow_le_pow_left₀ (sq_nonneg _) c 3]

/-- An elementary magnetic Sobolev estimate in density variables.
It is enough to control each directional derivative by the same d. -/
theorem density_sobolev {ρ d : Space → ℝ}
    (hc : ContDiff ℝ 1 ρ) (cp : HasCompactSupport ρ)
    (hi : Integrable d)
    (nn : ∀ x, 0 ≤ ρ x) (nd : ∀ x, 0 ≤ d x) (mass : (∫ x, ρ x) ≤ 1)
    (grad : ∀ x i, pd ρ i x ^ 2 ≤ 4 * ρ x * d x) :
    (∫ x, ρ x ^ 2)^2 ≤ 64 * (∫ x, d x)^3 := by
  have w (x) : ∑ i, pd ρ i x ^ 2 ≤ 4 * ρ x * (3 * d x) := by
    have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => grad x i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at e
    linarith only [e]
  have h := density_sobolev_sum hc cp (hi.const_mul 3) nn
    (fun x => mul_nonneg (by norm_num) (nd x)) mass w
  rw [integral_const_mul (3:ℝ)] at h
  linarith only [h]

end Zitter.SelfField
