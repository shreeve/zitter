/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Pointwise estimates for an internal spinor

Use the real inner product underlying a complex spinor fiber. The two
directions v and iv are orthogonal contractions when v = ψ / √(|ψ|²+ε²).
The real part along v measures the derivative of the regularized norm.
The imaginary part must use the rest of the gradient budget.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem orthogonal_budget (v w z : V) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (ho : inner ℝ v w = 0) :
    (inner ℝ v z) ^ 2 + (inner ℝ w z) ^ 2 ≤ ‖z‖ ^ 2 := by
  let a := inner ℝ v z
  let b := inner ℝ w z
  have h := sq_nonneg ‖z - (a • v + b • w)‖
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, ho,
    real_inner_comm v z, real_inner_comm w z, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at h
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) (sq_nonneg a)
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw 2) (sq_nonneg b)
  dsimp [a, b] at h e f
  linarith

/-- Bound the directional covariant derivative in the charge pairing
after removing the pointwise norm derivative. -/
theorem orbital_budget {n : ℕ} (K : Fin n → ℝ) (Z : Fin n → V)
    (v w : V) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ho : inner ℝ v w = 0) :
    (∑ i, K i * inner ℝ w (Z i)) ^ 2 ≤ (∑ i, K i ^ 2) *
      ((∑ i, ‖Z i‖ ^ 2) - ∑ i, (inner ℝ v (Z i)) ^ 2) := by
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ K
    (fun i => inner ℝ w (Z i))) ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [le_sub_iff_add_le, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by
    rw [add_comm]
    exact orthogonal_budget v w _ hv hw ho)

/-- The other pairing is with i(2μψ − c(dρ)v). Clifford multiplication
by a real vector is skew, so its two terms are real-orthogonal.
The bounds on the two vector lengths are included as hypotheses. -/
theorem clifford_budget (s d h : V) (μ K H : ℝ) (hd : ‖d‖ ^ 2 ≤ H)
    (hs : inner ℝ s d = 0) (hh : ‖h‖ ^ 2 ≤ K) :
    (inner ℝ ((2 * μ) • s - d) h) ^ 2 ≤ K * (4 * μ ^ 2 * ‖s‖ ^ 2 + H) := by
  have e := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm ((2 * μ) • s - d) h) 2
  rw [sq_abs, mul_pow, mul_comm (‖_‖ ^ 2) (‖h‖ ^ 2), norm_sub_sq_real, real_inner_smul_left, hs,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at e
  refine e.trans (mul_le_mul hh ?_ ?_ ((sq_nonneg _).trans hh))
  · linarith
  · rw [mul_zero, mul_zero, sub_zero]
    positivity

/-- Refined Kato estimate in a frame whose j axis follows the
amplitude gradient. Take Z i = c(eᵢ)∇ᵢψ, u the unit spinor (or
zero at a zero), and w = c(eⱼ)ψ/ρ. Dirac fixes both projected
sums. The statement also covers the one-dimensional case. -/
theorem eigenspinor_gradient {n : ℕ} (j : Fin n) (Z : Fin n → V)
    (u w : V) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ho : inner ℝ u w = 0)
    {d a : ℝ} (hd : ∑ i, inner ℝ u (Z i) = d * a)
    (hz : ∑ i, inner ℝ w (Z i) = 0) :
    (n : ℝ) ^ 2 * (inner ℝ w (Z j)) ^ 2 + (n - 1 : ℝ) * d ^ 2 * a ^ 2 ≤
      (n : ℝ) * (n - 1 : ℝ) * ∑ i, ‖Z i‖ ^ 2 := by
  let f (i : Fin n) : ℝ := (if i = j then (n : ℝ) else 0) - 1
  have h : ∑ i, f i ^ 2 = (n : ℝ) * (n - 1 : ℝ) := by
    have e (i : Fin n) : f i ^ 2 = (if i = j then (n : ℝ) ^ 2 - 2 * n else 0) + 1 := by
      unfold f
      split <;> ring
    simp only [e, Finset.sum_add_distrib]
    simp
    ring
  have hf : ∑ i, f i * inner ℝ w (Z i) = n * inner ℝ w (Z j) := by
    simp [f, sub_mul, ite_mul, Finset.sum_sub_distrib, hz]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun i => inner ℝ w (Z i))
  rw [h, hf] at h1
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => (1 : ℝ)) (fun i => inner ℝ u (Z i))
  simp [hd] at h2
  have h3 : ∑ i, (inner ℝ u (Z i)) ^ 2 + ∑ i, (inner ℝ w (Z i)) ^ 2 ≤
      ∑ i, ‖Z i‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => orthogonal_budget u w _ hu hw ho)
  have hp : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast j.pos)
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hp,
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nat.cast_nonneg n) hp)]

end Zitter.MassScale
