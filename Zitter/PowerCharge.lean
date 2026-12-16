/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MonomialWeight
import Zitter.PairNormalization

/-!
# Normalization of pairs of powers

The two sectors enter the number density additively. Calculate their
norms directly, including the axial label where division is unavailable.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}

theorem hopfForm_power (hi : i ≤ k) (x : Spacetime) :
    hopfForm k (X ^ i) x = hopfU x ^ (k-i) * hopfV x ^ i := by
  rw [hopfForm, Finset.sum_eq_single_of_mem i
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · simp [coeff_X_pow]
  intro j _ h
  simp [coeff_X_pow,h]

theorem power_degree (hi : i ≤ k) (c : ℂ) :
    (C c * X ^ i).natDegree ≤ k := by
  exact (natDegree_C_mul_le _ _).trans (by rwa [natDegree_X_pow])

theorem power_density (hi : i ≤ k) (c : ℂ) (x : Spacetime) :
    ‖hopfForm k (C c * X ^ i) x‖ ^ 2 * (lossDen x)⁻¹ ^ 2 =
      ‖c‖ ^ 2 * (‖hopfU x ^ (k-i) * hopfV x ^ i‖ ^ 2 * (lossDen x)⁻¹ ^ 2) := by
  rw [hopfForm_scale,hopfForm_power hi,norm_mul,mul_pow,mul_assoc]

theorem power_density_integral (hi : i ≤ k) (c : ℂ) (t : ℝ) :
    (∫ y, ‖hopfForm k (C c * X ^ i) (slice t y)‖ ^ 2 * (lossDen (slice t y))⁻¹ ^ 2) =
      ‖c‖ ^ 2 * monomialWeight (k-i) i := by
  simp_rw [power_density hi,lossDen_slice,integral_const_mul,monomialWeight_integral]
  rfl

theorem power_density_integrable (hi : i ≤ k) (c : ℂ) (t : ℝ) :
    Integrable (fun y => ‖hopfForm k (C c * X ^ i) (slice t y)‖ ^ 2 *
      (lossDen (slice t y))⁻¹ ^ 2) := by
  by_cases hc : c = 0
  · simp [hopfForm,hc]
  exact Integrable.of_integral_ne_zero ((power_density_integral hi c t).trans_ne
    (mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (monomialWeight_pos _ _)).ne')

/-- Number charge for any two monomials, including vanishing coefficients. -/
theorem hopfPair_power_charge (hi : i ≤ k) (hj : j ≤ k) (c d : ℂ) (m t : ℝ) :
    chargeAt (hopfPair k (C c * X ^ i) (C d * X ^ j) m) t =
      ‖c‖^2 * monomialWeight (k-i) i + ‖d‖^2 * monomialWeight (k-j) j := by
  rw [← profile_charge]
  simp only [profile,hopfPair_density,add_mul]
  rw [integral_add (power_density_integrable hi c t) (power_density_integrable hj d t),
    power_density_integral hi,power_density_integral hj]

end Zitter.SelfField
