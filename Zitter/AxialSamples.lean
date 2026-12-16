/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialSheetRuler

/-!
# Bias of two-point density readings

A finite secant misses the maximum absolute log slope strictly.
An interval of equality would force the electric potential to vanish
there, contradicting the positive Maxwell source.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 4 → ℝ
variable {m q s t T : ℝ} {z : State} {u : ℝ → State}

private theorem secant_eq {F D : ℝ → ℝ} {a b K : ℝ}
    (d : ∀ x, HasDerivAt F (D x) x) (bound : ∀ x, |D x| ≤ K) (lt : a < b)
    (e : ¬ |F b - F a| < K * (b - a)) : ∀ x ∈ Ioo a b, |D x| = K := by
  have le {s t : ℝ} (l : s < t) : |F t - F s| ≤ K * (t - s) := by
    have c : Continuous F := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
    obtain ⟨z, _, w⟩ := exists_hasDerivAt_eq_slope F D l c.continuousOn (fun y _ => d y)
    have p := bound z
    rwa [w, abs_div, abs_of_pos (sub_pos.mpr l), div_le_iff₀ (sub_pos.mpr l)] at p
  have k : 0 ≤ K := (abs_nonneg _).trans (bound a)
  have eq := (le lt).antisymm (le_of_not_gt e)
  intro x hx
  have c : HasDerivAt (fun y : ℝ => K * (y - a)) K x := by
    simpa using ((hasDerivAt_id' x).sub_const a).const_mul K
  have u (y) (hy : y ∈ Ioo a b) :=
    And.intro (abs_le.mp (le hy.1)) (abs_le.mp (le hy.2))
  rcases le_total 0 (F b - F a) with l | l
  · rw [abs_of_nonneg l] at eq
    have w : D x = K := by
      apply (d x).unique
      apply (c.const_add (F a)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      change F y = F a + K * (y - a)
      linarith only [eq, (u y hy).1.2, (u y hy).2.2]
    rw [w, abs_of_nonneg k]
  rw [abs_of_nonpos l] at eq
  have w : D x = -K := by
    apply (d x).unique
    apply (c.const_sub (F a)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    change F y = F a - K * (y - a)
    linarith only [eq, (u y hy).1.1, (u y hy).2.1]
  rw [w, abs_neg, abs_of_nonneg k]

private theorem equal_slots {x y : ℝ} (hm : 0 < m) (pos : 0 < x ^ 2 + y ^ 2)
    (h : |4 * m * x * y / (x ^ 2 + y ^ 2)| = 2 * m) : x ^ 2 = y ^ 2 := by
  rw [abs_div, abs_of_pos pos, div_eq_iff pos.ne'] at h
  have v := congrArg (fun t => t ^ 2) h
  simp only [sq_abs] at v
  have w : (2 * m * (x ^ 2 - y ^ 2)) ^ 2 = 0 := by linear_combination -v
  exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp w)).resolve_left (by positivity))

private theorem zero_patch {f g : ℝ → ℝ} {a b : ℝ}
    (df : ∀ y, HasDerivAt f (g y) y)
    (h : ∀ y ∈ Ioo a b, f y = 0) (y) (hy : y ∈ Ioo a b) : g y = 0 := by
  apply (df y).unique
  apply (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact h z hz

/-- Any finite secant of the exact log density has absolute slope
strictly less than 2m. A nonzero slope thus overestimates the length
when inverted. The height scale G is arbitrary. -/
theorem axial_sheet_samples (hm : 0 < m) (hq : q ≠ 0) (h : 0 < u 0 0 ^ 2 + u 0 1 ^ 2)
    (d : ∀ y, HasDerivAt u (axialSheetFlow m q (u y)) y)
    {G a b : ℝ} (hG : 0 < G) (lt : a < b) :
    |log (G * (u b 0 ^ 2 + u b 1 ^ 2)) - log (G * (u a 0 ^ 2 + u a 1 ^ 2))| < 2 * m * (b - a) := by
  have p := axial_density_pos hm.le h d
  have df (x) : HasDerivAt (fun y => log (G * (u y 0 ^ 2 + u y 1 ^ 2)))
      (4 * m * u x 0 * u x 1 / (u x 0 ^ 2 + u x 1 ^ 2)) x := by
    simpa only [mul_div_mul_left _ _ hG.ne'] using!
      ((axial_density_deriv (d x)).const_mul G).log (mul_pos hG (p x)).ne'
  have l (x) : |4 * m * u x 0 * u x 1 / (u x 0 ^ 2 + u x 1 ^ 2)| ≤ 2 * m := by
    rw [abs_div, abs_of_pos (p x), div_le_iff₀ (p x)]
    exact axial_density_rate hm.le _ _
  by_contra he
  have e (y) (hy : y ∈ Ioo a b) := equal_slots hm (p y) (secant_eq df l lt he y hy)
  have w (y) : HasDerivAt (fun x => u x 0 ^ 2 - u x 1 ^ 2) (4 * u y 2 * u y 0 * u y 1) y := by
    obtain ⟨f, g, _⟩ := axial_flow_parts (d y)
    convert (f.fun_pow 2).fun_sub (g.fun_pow 2) using 1
    ring
  have z (y) (hy : y ∈ Ioo a b) : u y 2 = 0 := by
    have t := zero_patch w (fun x hx => sub_eq_zero.mpr (e x hx)) y hy
    have f : u y 0 ≠ 0 := by intro hh; nlinarith [e y hy, p y]
    have g : u y 1 ≠ 0 := by intro hh; nlinarith [e y hy, p y]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp t).resolve_right g)).resolve_right f)).resolve_left (by norm_num)
  have z' := zero_patch (fun y => (axial_flow_parts (d y)).2.2.1) z
  obtain ⟨x, hx⟩ := exists_between lt
  exact (mul_pos (sq_pos_of_ne_zero hq) (p x)).ne'
    (zero_patch (fun y => (axial_flow_parts (d y)).2.2.2) z' x hx)

end Zitter.SelfField
