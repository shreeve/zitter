/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityInterlace

/-!
# Simplicity of each radial level and absence of simultaneous nodes
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem density_earlier (h : Channel k 1 e V P Q) (ha : 0 < a) (i : a ≤ r)
    (p : 0 < density P Q r) : 0 < density P Q a := by
  let K := 2 * |k| / a + 2
  have j (x : ℝ) (hx : x ∈ Icc a r) :
      -2 * k * (balance P Q x / x) - 2 * 1 * flow P Q x ≤ K * |density P Q x| := by
    have xp := ha.trans_le hx.1
    have u := (div_le_div_of_nonneg_right (balance_abs P Q x) xp.le).trans
      (div_le_div_of_nonneg_left (show 0 ≤ density P Q x by unfold density; positivity) ha hx.1)
    have y : -(k * (balance P Q x / x)) ≤ |k| * (density P Q x / a) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul,abs_div,abs_of_pos xp]
      exact mul_le_mul_of_nonneg_left u (abs_nonneg _)
    rw [abs_of_nonneg (show 0 ≤ density P Q x by unfold density; positivity)]
    unfold K
    simp only [div_eq_mul_inv] at y ⊢
    linarith only [y,(neg_le_abs _).trans (flow_abs P Q x)]
  exact lt_of_not_ge (fun y => p.not_ge
    ((scalar_barrier ha i (fun _ hx => h.density_step hx) j).1 y))

theorem density_live (h : Channel k 1 e V P Q) (ha : 0 < a) (hr : 0 < r)
    (i : P a ≠ 0 ∨ Q a ≠ 0) : 0 < density P Q r := by
  have q : 0 < density P Q a := by
    unfold density
    rcases i with j|j
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero j) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero j)
  rcases le_total a r with t|t
  · exact density_later h ha t q
  exact density_earlier h hr t q

theorem solution_unique (f : Channel k 1 e V P Q) (g : Channel k 1 e V A D)
    (ha : 0 < a) (l : P a = c * A a) (u : Q a = c * D a) (hr : 0 < r) :
    P r = c * A r ∧ Q r = c * D r := by
  have h : Channel k 1 e V (fun x => P x - c * A x) (fun x => Q x - c * D x) := by
    refine ⟨f.index,fun x hx => ?_,fun x hx => ?_⟩
    · refine ((f.upper x hx).sub ((g.upper x hx).const_mul c)).congr_deriv ?_
      ring
    refine ((f.lower x hx).sub ((g.lower x hx).const_mul c)).congr_deriv ?_
    ring
  by_contra b
  have w : P r - c * A r ≠ 0 ∨ Q r - c * D r ≠ 0 := by
    simpa only [ne_eq,sub_eq_zero] using (not_and_or.mp b)
  have j := density_live h hr ha w
  simp [density,l,u] at j

theorem Shot.simple (g : Shot k e V F) (h : Channel k 1 e V P Q) (b : Regular P Q) :
    ∃ c ≠ 0, ∀ r, 0 < r → P r = c * large k F r ∧ Q r = c * small k F r := by
  obtain ⟨a,p,t⟩ := b.live
  have y : P a * small k F a = Q a * large k F a := by
    unfold large small
    linear_combination exp (logLength k F a) * g.same_direction h b p
  obtain ⟨c,l,u⟩ : ∃ c, P a = c * large k F a ∧ Q a = c * small k F a := by
    rcases shot_live k F a with j|j
    · exact ⟨P a / large k F a,(div_mul_cancel₀ _ j).symm,by field_simp; exact y.symm⟩
    exact ⟨Q a / small k F a,by field_simp; exact y,(div_mul_cancel₀ _ j).symm⟩
  refine ⟨c,?_,fun _ hr => solution_unique h g.channel p l u hr⟩
  intro j
  rw [l,u,j,zero_mul,zero_mul] at t
  simp at t

end Zitter.BoundElectron.Parity
