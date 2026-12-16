/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarGlobal

/-!
# Short-interval control of a perturbed sheet

A small initial field may point inwards. We show that on a short
interval both amplitudes remain large enough to reverse that slope.
The constants are chosen for a uniform estimate, not for sharpness.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 6 → ℝ
variable {m q s t : ℝ} {z : State} {u : ℝ → State}
variable {w : ℝ}

private theorem fence {f g : ℝ → ℝ} (hs : 0 ≤ s) (b : s ≤ 1 / 2048)
    (e : f 0 = 0) (d : ∀ y ∈ Icc 0 s, HasDerivAt f (g y) y)
    (h : ∀ y ∈ Icc 0 s, f y ≤ 1 / 4 → g y ≤ 384) :
    f s ≤ 1 / 4 := by
  have p (y : ℝ) : HasDerivAt (fun x => 512 * x) 512 y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul 512
  have a := image_le_of_deriv_right_lt_deriv_boundary
    (f' := g) (B' := fun _ => 512)
    (fun y hy => (d y hy).continuousAt.continuousWithinAt)
    (fun y hy => (d y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
    (show f 0 ≤ 512 * 0 by rw [e,mul_zero]) p
    (fun y hy eq => lt_of_le_of_lt
      (h y (Ico_subset_Icc_self hy) (by linarith only [eq,hy.2,b])) (by norm_num))
    (right_mem_Icc.mpr hs)
  linarith only [a,b]

private theorem fence_both {f g : ℝ → ℝ}
    (hs : s ∈ Icc (-t) t) (b : |s| ≤ 1 / 2048) (e : f 0 = 0)
    (d : ∀ y ∈ Icc (-t) t, HasDerivAt f (g y) y)
    (h : ∀ y ∈ Icc (-t) t, f y ≤ 1 / 4 → |g y| ≤ 384) :
    f s ≤ 1 / 4 := by
  obtain ⟨i,j⟩ := hs
  rcases le_total 0 s with l | l
  · have r : Icc 0 s ⊆ Icc (-t) t := Icc_subset_Icc (by linarith) j
    exact fence l (abs_le.mp b).2 e (fun y hy => d y (r hy))
      (fun y hy u => (abs_le.mp (h y (r hy) u)).2)
  · have r (y) (hy : y ∈ Icc 0 (-s)) : -y ∈ Icc (-t) t :=
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have v (y) (hy : y ∈ Icc 0 (-s)) : HasDerivAt (fun x => f (-x)) (-g (-y)) y := by
      simpa using! (d _ (r y hy)).comp y (hasDerivAt_id' y).neg
    have a := fence (f := fun x => f (-x)) (neg_nonneg.mpr l) (by linarith [(abs_le.mp b).1])
      (by simpa using e : f (-0) = 0) v
      (fun y hy u => neg_le.mp (abs_le.mp (h _ (r y hy) u)).1)
    simpa using a

private theorem rhs_bound (hm : |m| ≤ 2) (hq : |q| ≤ 2)
    (hz : ∀ i, |z i| ≤ 4) (i : Fin 6) : |planarSystem m q z i| ≤ 64 := by
  have p {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4) : |a * b| ≤ 16 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have r (j) : |q ^ 2 * z j ^ 2| ≤ 64 := by
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hq 2)
      (pow_le_pow_left₀ (abs_nonneg _) (hz j) 2) (by positivity) (by positivity)).trans
        (by norm_num)
  have x : |m| ≤ 4 := by linarith
  fin_cases i
  · change |m*z 0 - z 3*z 1| ≤ 64
    exact (abs_sub _ _).trans ((add_le_add (p x (hz 0)) (p (hz 3) (hz 1))).trans (by norm_num))
  · change |z 2*z 0 - m*z 1| ≤ 64
    exact (abs_sub _ _).trans ((add_le_add (p (hz 2) (hz 0)) (p x (hz 1))).trans (by norm_num))
  · exact (hz 4).trans (by norm_num)
  · exact (hz 5).trans (by norm_num)
  · exact r 1
  · exact r 0

private theorem small_seed (hm : m ∈ Icc (1 : ℝ) 2) (hw : |w| ≤ 1 / 8192)
    (i : Fin 6) : |planarSeed m w i| ≤ 3 := by
  obtain ⟨a,b⟩ := hm
  fin_cases i <;> norm_num [planarSeed, abs_le] <;> constructor <;>
    linarith [(abs_le.mp hw).1,(abs_le.mp hw).2]

private theorem coord_bound {v : State} (a : (∑ i, (z i - v i) ^ 2) ≤ 1 / 4) (i) :
    |z i - v i| ≤ 1 / 2 := by
  have g := (Finset.single_le_sum (f := fun j => (z j - v j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans a
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith only [g]) (by norm_num)

/-- The state stays within one half of its central value in
each coordinate for |x| ≤ 1/2048 throughout the parameter box. -/
theorem near_planar_seed (hm : m ∈ Icc (1 : ℝ) 2) (hq : |q| ≤ 2) (hw : |w| ≤ 1 / 8192)
    (e : u 0 = planarSeed m w)
    (d : ∀ y ∈ Icc (-t) t, HasDerivAt u (planarSystem m q (u y)) y)
    (hs : s ∈ Icc (-t) t) (b : |s| ≤ 1 / 2048) (i : Fin 6) :
    |u s i - planarSeed m w i| ≤ 1 / 2 := by
  let z := planarSeed m w
  let f (y : ℝ) := ∑ j, (u y j - z j) ^ 2
  let g (y : ℝ) := ∑ j, 2 * (u y j - z j) * planarSystem m q (u y) j
  have df (y) (hy : y ∈ Icc (-t) t) : HasDerivAt f (g y) y := by
    unfold f g
    apply HasDerivAt.fun_sum
    intro j _
    simpa using! (((hasDerivAt_pi.mp (d y hy)) j).sub_const (z j)).fun_pow 2
  refine coord_bound (z := u s) (v := z) (fence_both (f := f) hs b (by simp [f,e,z]) df ?_) i
  intro y _ a
  have c := coord_bound (z := u y) (v := z) a
  have v (j) : |u y j| ≤ 4 := by
    have h := abs_sub_abs_le_abs_sub (u y j) (z j)
    have k : |z j| ≤ 3 := small_seed hm hw j
    linarith [c j]
  have l := rhs_bound (show |m| ≤ 2 by rw [abs_of_pos (by linarith [hm.1])]; exact hm.2) hq v
  unfold g
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (64:ℝ)) ?_).trans (by norm_num))
  intro j _
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have k : 2 * |u y j - z j| ≤ 1 := by linarith [c j]
  exact (mul_le_mul k (l j) (abs_nonneg _) zero_le_one).trans (by norm_num)
end Zitter.SelfField
