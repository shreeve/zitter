/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.OrderedMasses

/-!
# The first degree that can isolate an arbitrary ordered triple

A sum of three squares encodes a supplied target by its sum, sum of
squares and product. The construction makes clear which parameters
would have to be explained to make a physical prediction.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

open Filter Topology MvPolynomial
private abbrev Potential := MvPolynomial (Fin 3) ℝ
private abbrev X₃ (i : Fin 3) : Potential := X i
variable {x y z : ℝ}

private theorem sextic_data (s q r : ℝ) :
    ∃ V : Potential, V.IsSymmetric ∧ V.totalDegree ≤ 6 ∧
      ∀ a b c : ℝ, eval ![a, b, c] V =
        (a + b + c - s) ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2 - q) ^ 2 + (a * b * c - r) ^ 2 := by
  let S := ∑ i, X₃ i
  let Q := ∑ i, X₃ i ^ 2
  let R := ∏ i, X₃ i
  have hs : S.IsSymmetric := by
    intro e
    simp only [S, X₃, map_sum, rename_X]
    exact Equiv.sum_comp e (fun i => X₃ i)
  have hq : Q.IsSymmetric := by
    intro e
    simp only [Q, X₃, map_sum, map_pow, rename_X]
    exact Equiv.sum_comp e (fun i => X₃ i ^ 2)
  have hr : R.IsSymmetric := by
    intro e
    simp only [R, X₃, map_prod, rename_X]
    exact Equiv.prod_comp e (fun i => X₃ i)
  have ds : S.totalDegree ≤ 3 := by
    rw [show S = X₃ 0 + X₃ 1 + X₃ 2 from Fin.sum_univ_three _]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans ?_) ?_)
    all_goals simp [X₃]
  have dq : Q.totalDegree ≤ 3 := by
    unfold Q
    rw [Fin.sum_univ_three]
    have h (i : Fin 3) : (X₃ i ^ 2).totalDegree ≤ 3 :=
      (totalDegree_pow _ _).trans (by simp [X₃])
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (h _) (h _))) (h _))
  have dr : R.totalDegree ≤ 3 := by
    unfold R
    rw [Fin.prod_univ_three]
    have h := totalDegree_mul (X₃ 0) (X₃ 1)
    have l := totalDegree_mul (X₃ 0 * X₃ 1) (X₃ 2)
    simp only [X₃, totalDegree_X] at h l ⊢
    omega
  have d {U : Potential} (h : U.totalDegree ≤ 3) (k : ℝ) :
      ((U - C k) ^ 2).totalDegree ≤ 6 := by
    have hd := totalDegree_sub U (C k)
    rw [totalDegree_C] at hd
    exact (totalDegree_pow _ _).trans (by omega)
  refine ⟨(S - C s) ^ 2 + (Q - C q) ^ 2 + (R - C r) ^ 2, ?_, ?_, ?_⟩
  · intro e
    rw [map_add, map_add, map_pow, map_pow, map_pow, map_sub, map_sub, map_sub,
      hs e, hq e, hr e, rename_C, rename_C, rename_C]
  · exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (d ds s) (d dq q))) (d dr r))
  intro a b c
  simp [S,Q,R,Fin.sum_univ_three,Fin.prod_univ_three,X₃]

private theorem match_squares {u v w : ℝ} (hy : x < y) (hz : y < z) (hv : u < v)
    (hw : v < w) (h : (u + v + w - (x + y + z)) ^ 2 +
      (u ^ 2 + v ^ 2 + w ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 + (u * v * w - x * y * z) ^ 2 ≤ 0) :
    u = x ∧ v = y ∧ w = z := by
  have h₁ : u + v + w = x + y + z := by
    by_contra ne
    linarith only [h, sq_pos_of_ne_zero (sub_ne_zero.mpr ne),
      sq_nonneg (u ^ 2 + v ^ 2 + w ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)),
      sq_nonneg (u * v * w - x * y * z)]
  have h₂ : u ^ 2 + v ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
    by_contra ne
    linarith only [h, sq_pos_of_ne_zero (sub_ne_zero.mpr ne),
      sq_nonneg (u + v + w - (x + y + z)),
      sq_nonneg (u * v * w - x * y * z)]
  have h₃ : u * v * w = x * y * z := by
    by_contra ne
    linarith only [h, sq_pos_of_ne_zero (sub_ne_zero.mpr ne),
      sq_nonneg (u + v + w - (x + y + z)),
      sq_nonneg (u ^ 2 + v ^ 2 + w ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2))]
  exact ordered_triple hy hz hv hw h₁ (by nlinarith only [congrArg (· ^ 2) h₁, h₂]) h₃

/-- Every ordered positive triple is the unique ordered zero of a
nonnegative symmetric polynomial of degree exactly six. The target
invariants are supplied, not inferred from symmetry. -/
theorem sextic_selection (hx : 0 < x) (hy : x < y) (hz : y < z) :
    ∃ V : Potential, V.IsSymmetric ∧ V.totalDegree = 6 ∧
      eval ![x, y, z] V = 0 ∧ (∀ u v w : ℝ, 0 ≤ eval ![u, v, w] V) ∧
      ∀ u v w : ℝ, u < v → v < w → eval ![u, v, w] V ≤ 0 → u = x ∧ v = y ∧ w = z := by
  obtain ⟨V, h, d, e⟩ := sextic_data (x + y + z) (x ^ 2 + y ^ 2 + z ^ 2) (x * y * z)
  have h₀ : eval ![x, y, z] V = 0 := by rw [e]; ring
  have hl (u v w : ℝ) (hu : u < v) (hv : v < w) (he : eval ![u, v, w] V ≤ 0) :
      u = x ∧ v = y ∧ w = z := match_squares hy hz hu hv (by rwa [e] at he)
  refine ⟨V, h, le_antisymm d ?_, h₀, ?_, hl⟩
  · by_contra! lt
    obtain ⟨u, v, w, _, hu, hv, _, ne, _, _, le⟩ := symmetric_competitor h (by omega) hx hy hz
      (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    exact ne (hl u v w hu hv (le.trans_eq h₀)).1
  intro u v w
  rw [e]
  positivity

end Zitter.Spectroscopy
