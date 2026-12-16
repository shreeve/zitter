/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainCondition

/-!
# Optimal polynomial subtraction in the inverse mass coordinate

The exact vanishing moments let us multiply the kernel by any
polynomial of degree at most n taking the value one at its pole.
A normalized Chebyshev polynomial minimizes the uniform size of that
multiplier on the pair interval. The optimization concerns the uniform
multiplier, independent of the shape of the signed density.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


open Polynomial Chebyshev

variable {g : ℝ → ℝ} {n : ℕ} {x v B : ℝ}

/-- Normalized Chebyshev multiplier. Its value at the pole is one. -/
def filterPoly (n : ℕ) (x : ℝ) := C (amplification n x)⁻¹ * mapped n

theorem filter_degree (n : ℕ) (x : ℝ) : (filterPoly n x).natDegree ≤ n :=
  (natDegree_C_mul_le ..).trans (mapped_degree n)

theorem filter_outside (n : ℕ) (hx : 0 < x) : (filterPoly n x).eval (-1/x) = 1 := by
  rw [filterPoly, eval_mul, eval_C, mapped_outside, inv_mul_cancel₀ (amplification_pos n hx).ne']

theorem filter_bound (n : ℕ) (hx : 0 < x) (hv : v ∈ Icc (0 : ℝ) (1 / 4)) :
    |(filterPoly n x).eval v| ≤ (amplification n x)⁻¹ := by
  have a := inv_pos.mpr (amplification_pos n hx)
  rw [filterPoly, eval_mul, eval_C, abs_mul, abs_of_pos a]
  exact mul_le_of_le_one_right a.le (mapped_bound n hv)

/-- The bound is attained at the high-mass endpoint. -/
theorem filter_at_zero (n : ℕ) (x : ℝ) :
    (filterPoly n x).eval 0 = (amplification n x)⁻¹ := by
  simp [filterPoly, mapped]

/-- No other multiplier with the same normalization and degree can
uniformly improve this bound on the full pair interval. -/
private theorem minimax_pos (hx : 0 < x) {p : ℝ[X]} (hp : p.natDegree ≤ n) (e : p.eval (-1 / x) = 1)
    (hb : 0 < B) (b : ∀ v ∈ Icc (0 : ℝ) (1 / 4), |p.eval v| ≤ B) :
    (amplification n x)⁻¹ ≤ B := by
  let q : ℝ[X] := C B⁻¹ * p.comp (C (1/8) * (1-X))
  have deg : q.natDegree ≤ n := by
    refine (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_comp]
    refine (Nat.mul_le_mul hp ((natDegree_C_mul_le ..).trans (natDegree_sub_le _ _))).trans ?_
    simp
  have eval (t : ℝ) : q.eval t = B⁻¹ * p.eval (1/8 * (1-t)) := by
    simp only [q,eval_mul,eval_C,eval_comp,eval_sub,eval_one,eval_X]
  have h (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : |q.eval t| ≤ 1 := by
    rw [eval,abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb,mul_one]
    apply b
    constructor <;> linarith [ht.1,ht.2]
  have l : q.eval (1+8/x) ≤ amplification n x :=
    eval_iterate_derivative_le_of_forall_abs_le_one (k := 0)
      (le_add_of_nonneg_right (by positivity))
      (degree_le_of_natDegree_le deg) h
  rw [eval, show (1:ℝ)/8 * (1-(1+8/x)) = -1/x by ring,e,mul_one] at l
  exact (inv_le_comm₀ (amplification_pos n hx) hb).mpr l

/-- Optimality also rules out a putative zero bound. -/
theorem minimax (hx : 0 < x) {p : ℝ[X]} (hp : p.natDegree ≤ n) (e : p.eval (-1 / x) = 1)
    (b : ∀ v ∈ Icc (0 : ℝ) (1 / 4), |p.eval v| ≤ B) :
    (amplification n x)⁻¹ ≤ B := by
  have h : 0 ≤ B := (abs_nonneg _).trans (b 0 (by norm_num))
  by_contra! l
  obtain ⟨c,a,d⟩ := exists_between l
  exact (minimax_pos hx hp e (h.trans_lt a) (fun v hv => (b v hv).trans a.le)).not_gt d

/-- Exactness for any density satisfying the moment cancellations. -/
theorem filter_identity (hx : 0 < x) (i : IntegrableOn g (Icc 0 1))
    (vanish : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0) :
    (∫ v in Icc (0 : ℝ) 1, (filterPoly n x).eval v * (g v / (v + 1/x))) =
      ∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x) := by
  rw [Cut.at_polynomial i hx vanish (filter_degree n x),filter_outside n hx,one_mul]

/-- Same signed-integral target with a smaller pointwise weight. -/
theorem filtered_dispersion (S : Species) (α : ℝ) (n : ℕ) (hx : 0 < x) :
    (∫ v in Icc (0 : ℝ) 1, (filterPoly n x).eval v * (spectrum S α (n+1) v / (v + 1/x))) =
      response S α x ^ (n+1) := by
  rw [filter_identity hx (spectral_int S α _) (signed_moments S α n).1,
    ← chain_dispersion S α (Nat.succ_pos n) hx]

end Zitter.BubbleChain
