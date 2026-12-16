/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapInteger

/-!
# How large would the simplest two-loop fixed-point candidate be?

Take SU(N), with F Dirac flavors in the fundamental representation.
Freeze the two-loop fixed-point value across the whole ladder band.
This ansatz discards running and has no controlled precision at the
tiny fractional excess required here. The conclusion applies to
that algebraic candidate alone.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

private theorem color_cost {n p : ℝ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (h : (25 * n ^ 2 - 15) * p - 6 * n < 0.0035504 * (18 * n ^ 3 - 12 * n - (13 * n ^ 2 - 3) * p)) :
    391 * p < n := by
  have hn' : 0 < n := by linarith
  have hp' : 0 < p := by linarith
  have h₂ : 4 ≤ n ^ 2 := by nlinarith
  have hD : 0 ≤ (13 * n ^ 2 - 3) * p := mul_nonneg (by linarith) hp'.le
  have hP := mul_le_mul_of_nonneg_right hp (sq_nonneg n)
  have hQ := mul_le_mul_of_nonneg_right h₂ hp'.le
  have hlo : 18 * n ^ 2 ≤ (25 * n ^ 2 - 15) * p - 6 * n := by
    nlinarith only [hQ, hP, mul_le_mul_of_nonneg_right hn hn'.le]
  have hb : 280 < n := by
    by_contra! he
    linarith only [h, hlo, hD, hn', mul_le_mul_of_nonneg_right he (sq_nonneg n), h₂]
  by_contra! he
  have hc := mul_le_mul_of_nonneg_right he (sq_nonneg n)
  have hlarge : 280 ^ 2 ≤ n ^ 2 := by nlinarith
  linarith only [h, hc, hP, hp', mul_le_mul_of_nonneg_right hlarge hp'.le,
    mul_le_mul_of_nonneg_right hb.le hn'.le, hn']

/-- The fixed-point ansatz at an electron-like hierarchy requires
at least 392 colors and 1567 fundamental Dirac flavors. The displayed
polynomials encode the two-loop coefficients and the ladder Casimir. -/
theorem fundamental_cost {N F : ℕ} {a : ℝ} (hN : 2 ≤ N)
    (hd : 0 < (13 * (N : ℝ) ^ 2 - 3) * F - 34 * (N : ℝ) ^ 3)
    (ha : 4 * a * ((13 * (N : ℝ) ^ 2 - 3) * F - 34 * (N : ℝ) ^ 3) =
      6 * ((N : ℝ) ^ 2 - 1) * (11 * N - 2 * F))
    (hw : 4 * a - 1 ∈ Ioo 0.0034591 0.0035504) : 392 ≤ N ∧ 1567 ≤ F := by
  let n := (N : ℝ)
  let p := 4 * n - F
  let D := (13 * n ^ 2 - 3) * F - 34 * n ^ 3
  have hn : 2 ≤ n := by unfold n; exact_mod_cast hN
  have eq : (4 * a - 1) * D = (25 * n ^ 2 - 15) * p - 6 * n := by
    unfold D p n
    linear_combination ha
  have hD : D = 18 * n ^ 3 - 12 * n - (13 * n ^ 2 - 3) * p := by unfold p D; ring
  have hp : 0 < p := by
    have he : 0 < (4 * a - 1) * D := mul_pos (by linarith [hw.1]) hd
    exact pos_of_mul_pos_right (by linarith : 0 < (25 * n ^ 2 - 15) * p) (by nlinarith)
  have hp' : (F : ℝ) < 4 * N := by unfold p n at hp; linarith
  norm_cast at hp'
  have h1 : 1 ≤ p := by
    unfold p n
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : 1 + F ≤ 4 * N)
  have hh := mul_lt_mul_of_pos_right hw.2 hd
  have he := color_cost hn h1 (by rw [← eq, ← hD]; exact hh)
  have hv : (391 : ℝ) * (4 * N) < N + 391 * F := by unfold p n at he; linarith
  norm_cast at hv
  omega

/-- The color bound is sharp for the necessary interval test alone.
It does not certify an actual mass prediction. -/
theorem color_window_example :
    (6 * ((392 : ℝ) ^ 2 - 1) * (11 * 392 - 2 * 1567) /
      ((13 * (392 : ℝ) ^ 2 - 3) * 1567 - 34 * 392 ^ 3) - 1) ∈ Ioo 0.0034591 0.0035504 := by
  norm_num

end Zitter.MassScale
