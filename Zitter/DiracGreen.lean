/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Yukawa
import Zitter.StaticPotential

/-!
# From the Dirac Green representation to a pointwise density bound

Use the ordinary Euclidean norm on four complex components. At frequency
ω in the mass gap, the free Green kernel is (T + mβ + ω) applied to Yukawa.
The Green representation and Hardy estimate are explicit inputs.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Spin := EuclideanSpace ℂ (Fin 4)

theorem column_norm_sq (u : Spin) : ‖u‖^2 = waveCurrent u.ofLp 0 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  rfl

private theorem beta_norm (u : Spin) :
    ‖WithLp.toLp 2 (CorrelationCircle.B.mulVec u.ofLp)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem spatial_norm (d : Space) (u : Spin) :
    ‖WithLp.toLp 2 (staticAction 0 d u.ofLp)‖ = ‖d‖ * ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, column_norm_sq, column_norm_sq]
  simp [static_square]

/-- A uniform pointwise norm estimate for the static potential with
the coupling included. No normalization or division at a node is needed. -/
theorem static_norm {φ P g : ℝ} {a : Space} (u : Spin)
    (cone : ‖a‖ ≤ φ) (peak : φ ≤ P) (hg : 0 ≤ g) :
    ‖g • WithLp.toLp 2 (staticAction φ a u.ofLp)‖ ≤ 2*g*P*‖u‖ := by
  have h : WithLp.toLp 2 (staticAction φ a u.ofLp) =
      φ • u + WithLp.toLp 2 (staticAction 0 a u.ofLp) := by
    ext i
    simp [staticAction, sub_eq_add_neg]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
  have e := norm_add_le (φ • u) (WithLp.toLp 2 (staticAction 0 a u.ofLp))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg a).trans cone),
    spatial_norm] at e
  have b : φ * ‖u‖ + ‖a‖ * ‖u‖ ≤ 2*P*‖u‖ := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_left (e.trans b) hg]

/-- Matrix multiplying Gκ in the free Dirac resolvent at displacement z.
The last term is +i(κ + 1/r) α·n because staticAction 0 n is −α·n. -/
def greenMatrix (m ω κ : ℝ) (z : Space) (u : Spin) : Spin :=
  ω • u + m • WithLp.toLp 2 (CorrelationCircle.B.mulVec u.ofLp) -
    Complex.I • (κ + ‖z‖⁻¹) •
      WithLp.toLp 2 (staticAction 0 (‖z‖⁻¹ • z) u.ofLp)

theorem green_norm {m ω κ : ℝ} (hm : 0 < m) (hw : |ω| ≤ m) (hk : 0 < κ)
    (z : Space) (u : Spin) :
    ‖greenMatrix m ω κ z u‖ ≤ (2*m + κ + ‖z‖⁻¹) * ‖u‖ := by
  have h : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hz : z = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  unfold greenMatrix
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, norm_smul, beta_norm, spatial_norm, Complex.norm_I,
    one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm,
    abs_of_pos (by positivity : 0 < κ + ‖z‖⁻¹)]
  linarith [mul_le_mul_of_nonneg_right hw (norm_nonneg u),
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg u) h)
      (by positivity : 0 ≤ κ + ‖z‖⁻¹)]

/-- Pointwise density bound from the matrix Green representation in the
gap. V is the L² norm of the whole potential term v. The bound pot follows
from static_norm, and hardy is the three-dimensional Hardy estimate. -/
theorem green_density (ψ v : Space → Spin) (x : Space) {κ m ω V P g : ℝ}
    (hk : 0 < κ) (hm : 0 < m) (hw : |ω| ≤ m)
    (hV : 0 ≤ V) (hP : 0 ≤ P) (hg : 0 ≤ g)
    (pot : ∀ y, ‖v y‖ ≤ 2 * g * P * ‖ψ y‖)
    (hf : Integrable (fun y => ‖v y‖ ^ 2))
    (hh : Integrable (fun y => (‖y - x‖⁻¹ * ‖ψ y‖) ^ 2))
    (hfk : Integrable (fun y => yukawa κ ‖y - x‖ * ‖v y‖))
    (hhk : Integrable (fun y => yukawa κ ‖y - x‖ * (‖y - x‖⁻¹ * ‖ψ y‖)))
    (hF : (∫ y, ‖v y‖ ^ 2) = V ^ 2)
    (hardy : (∫ y, (‖y - x‖⁻¹ * ‖ψ y‖) ^ 2) ≤ 4 * P ^ 2)
    (green : ψ x = -∫ y, yukawa κ ‖y - x‖ • greenMatrix m ω κ (x - y) (v y)) :
    8*Real.pi*κ * ‖ψ x‖^2 ≤ ((2*m + κ)*V + 4*g*P^2)^2 := by
  refine yukawa_bound x (fun y => ‖v y‖) (fun y => ‖y - x‖⁻¹ * ‖ψ y‖) hk hm hV hP hg
    (norm_nonneg _) hf hh hfk hhk hF hardy ?_
  rw [green, norm_neg, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hfk.const_mul _) (hhk.const_mul _)]
  apply norm_integral_le_of_norm_le ((hfk.const_mul _).add (hhk.const_mul _))
  filter_upwards with y
  have h := green_norm hm hw hk (x-y) (v y)
  rw [norm_sub_rev] at h
  have kp : 0 ≤ yukawa κ ‖y - x‖ := by unfold yukawa; positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg kp]
  simp only [Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_left h kp, mul_le_mul_of_nonneg_left (pot y)
    (mul_nonneg kp (inv_nonneg.mpr (norm_nonneg (y-x))))]

end Zitter.SelfField
