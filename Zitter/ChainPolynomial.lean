/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainProfile

/-!
# Polynomial bounds for the equal-mass logarithm

Write t - Pₑ(t) as a power series with positive coefficients in r.
Extending the tail by a constant or a line in its index traps it
between two short polynomials on the entire integration domain.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable {r t : ℝ}

private def a (j : ℕ) := 12 / (((j : ℝ)+1) * (j+3) * (j+4))
private def tail (j : ℕ) :=
  2/((j:ℝ)+1) + 2/((j:ℝ)+2) - 4/((j:ℝ)+3)
private def slope (j : ℕ) := 12/((j:ℝ)+3)

private theorem a_pos (j : ℕ) : 0 ≤ a j := by unfold a; positivity

private theorem telescopes (j : ℕ) :
    a j = tail j - tail (j+1) ∧
    a j * ((j:ℝ)+1) = slope j - slope (j+1) := by
  unfold a tail slope
  push_cast
  rw [show (j:ℝ)+1+1 = j+2 by ring, show (j:ℝ)+1+2 = j+3 by ring,
    show (j:ℝ)+1+3 = j+4 by ring]
  constructor <;> field_simp <;> ring

private theorem tail_sum (m : ℕ) :
    HasSum (fun i => a (i+m)) (tail m) ∧
    HasSum (fun i : ℕ => a (i+m) * (((i+m : ℕ):ℝ)+1)) (slope m) := by
  have v (x c : ℝ) : Tendsto (fun i : ℕ => x/(((i+m:ℕ):ℝ)+c)) atTop (𝓝 0) := by
    simp only [Nat.cast_add]
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  have d : Tendsto (fun i => tail (i+m)) atTop (𝓝 0) := by
    simpa only [zero_add, sub_zero, tail] using (((v 2 1).add (v 2 2)).sub (v 4 3))
  have f : Tendsto (fun i : ℕ => slope (i+m)) atTop (𝓝 0) := v 12 3
  have b (i : ℕ) : i+m+1 = i+1+m := by omega
  constructor
  · apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => a_pos (i+m)) _).mpr
    have h := d.const_sub (tail m)
    rw [sub_zero] at h
    refine h.congr (fun n => ?_)
    simp only [fun i => (telescopes i).1, b]
    simpa using (Finset.sum_range_sub' (fun i => tail (i+m)) n).symm
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => mul_nonneg (a_pos (i+m)) (by positivity)) _).mpr
  have h := f.const_sub (slope m)
  rw [sub_zero] at h
  refine h.congr (fun n => ?_)
  simp only [fun i => (telescopes i).2, b]
  simpa using (Finset.sum_range_sub' (fun i => slope (i+m)) n).symm

private theorem exact_series (ht : 0 < t) :
    HasSum (fun i => a i * param t^(i+1)) (t - curve electron t) := by
  have r := param_range ht
  have h := hasSum_pow_div_log_of_abs_lt_one
    (show |param t| < 1 by rw [abs_of_pos r.1]; exact r.2)
  have e : curve electron t = vpLog (transfer (param t)) := by
    change (∑ _i : Fin 1, vpLog (1 * transfer (param t))) / (↑(1:ℕ) : ℝ) = _
    simp
  rw [show 1-param t = exp (-t) by unfold param; ring, log_exp, neg_neg] at h
  rw [e]
  refine (h.sub (polarization_series r)).congr_fun (fun i => ?_)
  unfold a coeff
  field_simp
  ring

private theorem chord (hr : r ∈ Ioo (0 : ℝ) 1) (k : ℕ) (hk : 2 ≤ k) :
    (5*r^4-4*r^5) + (r^5-r^4)*(k:ℝ) ≤ r^k := by
  have p := hr.1
  rcases le_or_gt 4 k with h | h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, Nat.cast_add]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left
      (one_add_mul_sub_le_pow (by linarith : -1 ≤ r) n) (pow_nonneg p.le 4)]
  interval_cases k
  · norm_num
    linarith only [show 0 ≤ r^2 * (1-r)^2 * (2*r+1) by positivity]
  norm_num
  linarith only [show 0 ≤ r^3 * (1-r)^2 by positivity]

private theorem bracket (g : r ∈ Ioo (0 : ℝ) 1) {A : ℝ}
    (ex : HasSum (fun i => a i * r ^ (i + 1)) A) :
    A ∈ Icc (r + (r^4+r^5)/3) (r + 3/10*r^2 + 11/30*r^3) := by
  have u := (hasSum_nat_add_iff' 2 (f := fun i => a i * r ^ (i + 1))).mpr ex
  have v := (hasSum_nat_add_iff' 1 (f := fun i => a i * r ^ (i + 1))).mpr ex
  have h := tail_sum 1
  have l := (h.1.mul_left (5*r^4-4*r^5)).add (h.2.mul_left (r^5-r^4))
  have w := (tail_sum 2).1.mul_right (r^3)
  have e0 (i : ℕ) : a (i+2)*r^(i+2+1) ≤ a (i+2)*r^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g.1.le g.2.le
      (by omega : 3 ≤ i+2+1)) (a_pos (i+2))
  have e := hasSum_le e0 u w
  have e1 (i : ℕ) : (5*r^4-4*r^5)*a (i+1) + (r^5-r^4)*(a (i+1)*(((i+1:ℕ):ℝ)+1)) ≤
      a (i+1)*r^(i+1+1) := by
    have hq := mul_le_mul_of_nonneg_left (chord (r := r) g (i+1+1) (by omega)) (a_pos (i+1))
    rw [show (((i+1+1:ℕ):ℝ)) = ((i+1:ℕ):ℝ)+1 by push_cast; ring] at hq
    linarith only [hq]
  have z := hasSum_le e1 l v
  norm_num [Finset.sum_range_succ, a, tail, slope] at e z
  constructor <;> linarith only [e,z]

/-- Two small polynomials enclose the exact electron loop in t coordinates. -/
theorem electron_profile (ht : 0 < t) :
    let r := param t
    curve electron t ∈ Icc (t - (r + 3/10*r^2 + 11/30*r^3))
      (t - (r + (r^4+r^5)/3)) := by
  have e := bracket (param_range ht) (exact_series ht)
  dsimp only
  constructor <;> linarith only [e.1,e.2]

end Zitter.BubbleChain
