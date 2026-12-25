/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPMatch

/-!
# Hydrogen forces an error on at least one of the two absolute levels
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {M B δ l d H : ℝ}

theorem binding_miss (hm : H ≤ M) (h : 0 < H)
    (a : B ≤ l) (b : d ≤ δ) (w : 2 * r < d)
    (s : 2 * (l - r) ^ 2 ≤ H * (d - 2 * r))
    (p : 0 < e) (i : e < E) (j : E < 1) (v : 1 < 2 * e ^ 2)
    (u : E ^ 2 - e ^ 2 ≤ (1 - e ^ 2) ^ 2) :
    r < B - M * (1 - e) ∨ r < M * (1 - E) - (B - δ) := by
  have m := h.trans_le hm
  let x := M * (1 - e)
  have g : M * (M * (E - e)) < 2 * x ^ 2 := by
    unfold x
    linarith only [mul_lt_mul_of_pos_left (p_quadratic_algebra p i u j) (sq_pos_of_pos m)]
  by_cases z : B < r
  · exact Or.inr (by linarith only [z,b,w,mul_pos m (sub_pos.mpr j)])
  have q : 2 * (B - r) ^ 2 ≤ M * (δ - 2 * r) := calc
    _ ≤ 2 * (l - r) ^ 2 := by
      gcongr
      exact sub_nonneg.mpr (not_lt.mp z)
    _ ≤ _ := s.trans (mul_le_mul hm (sub_le_sub b le_rfl) (sub_nonneg.mpr w.le) m.le)
  by_cases n : x < B - r
  · exact Or.inl (by change r < B - x; linarith only [n])
  by_cases f : e ≤ 3 / 4
  · have t₁ : 2 * e ^ 2 - 1 ≤ 1 / 8 := by nlinarith only [p,f]
    have t₂ := pow_le_pow_left₀ (sub_nonneg.mpr v.le) t₁ 2
    have t₃ : E < 7 / 8 := by nlinarith only [t₂,u]
    have t₄ := mul_lt_mul_of_pos_left t₃ (sq_pos_of_pos m)
    refine Or.inr ?_
    apply lt_of_mul_lt_mul_left _ m.le
    linarith only [q,t₄,sq_nonneg (4 * (B - r) - M)]
  have o : 0 ≤ M - 2 * (x + (B - r)) := by
    have a₁ : 4 * x < M := by
      unfold x
      linarith only [mul_lt_mul_of_pos_left (not_le.mp f) m]
    linarith only [a₁,n]
  have f := mul_nonneg (sub_nonneg.mpr (not_lt.mp n)) o
  refine Or.inr ?_
  apply lt_of_mul_lt_mul_left _ m.le
  dsimp only [x] at f g
  linarith only [g,q,f]

/-- Measured bindings in MHz are B and B-δ relative to the same threshold.
The tolerances include both bare and reduced mass choices. The charge
and every part of its positive spherical profile are free. -/
theorem hydrogen_level_error (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hm : 123491000000000 ≤ M) (hb : B ≤ 822026510) (hd : 10968.83 ≤ δ)
    (i : IsLeast (angularLevels 0 true (shells μ)) e)
    (j : IsLeast (angularLevels 1 false (shells μ)) E) :
    (12.538 < B - M * (1 - e) ∨ 12.538 < M * (1 - E) - (B - δ)) ∧
    (123558996000000 ≤ M →
      15.549 < B - M * (1 - e) ∨ 15.549 < M * (1 - E) - (B - δ)) := by
  have a := angular_minimum 0 true hz hu
  have b := angular_minimum 1 false hz hu
  simp only [signedMass, Bool.false_eq_true, ite_false,ite_true,neg_neg,Nat.cast_one,
    Nat.cast_zero,zero_add,show (1 : ℝ) + 1 = 2 by norm_num] at a b
  rw [i.unique a,j.unique b]
  have p := (channel_minimum μ (k := 1) (by norm_num) hz hu).2.1.1
  have u := (channel_minimum μ (k := -2) (by norm_num) hz hu).2.1.2
  have f := p_doublet hz hu
  exact ⟨binding_miss hm (by norm_num) hb hd (by norm_num) (by norm_num)
    p f.1 u f.2.1 f.2.2.1, fun k =>
    binding_miss k (by norm_num) hb hd (by norm_num) (by norm_num)
    p f.1 u f.2.1 f.2.2.1⟩

end Zitter.BoundElectron
