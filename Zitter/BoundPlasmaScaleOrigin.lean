/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaScaleSkew

/-!
# A strictly positive comparison starts at the origin
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}

variable {S : ℝ → ℝ}


theorem scaled_start (f : Shot k 1 (scaledField S u a) F) (hu : 0 < u) (ha : 0 < a)
    (s : ∀ x, 0 < x → S x ∈ Icc (0 : ℝ) 1)
    (j : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < S x) :
    ∀ᶠ x in 𝓝[>] 0, |F (a * x) - startAngle k| < π / 4 ∧
      (k < 0 → 0 < small k F (a * x)) ∧ (¬ k < 0 → small k F (a * x) < 0) := by
  obtain ⟨c,_,m,t⟩ := f.origin
  filter_upwards [(dilate_zero ha).eventually t,Ioo_mem_nhdsGT one_pos] with x hx i
  refine ⟨hx.trans_lt m,fun hk => ?_,fun hk => ?_⟩
  · have w (r : ℝ) (hr : 0 < r) : 0 ≤ F r := by
      simpa [startAngle,hk] using (vacuum_shot f.index).local_order f
        (fun y hy => by
          rw [ite_eq_left hk,sub_zero,le_sub_self_iff]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le)
              (s _ (div_pos hy.1 ha)).1) hy.1.le) hr
    have p := mul_pos ha i.1
    have y : 0 < F (a * x) := by
      refine (w _ p).lt_of_ne ?_
      intro l
      have g : IsLocalMin F (a * x) := by
        filter_upwards [lt_mem_nhds p] with r hr using l.ge.trans (w r hr)
      have e := g.hasDerivAt_eq_zero (f.step _ p)
      rw [← l,phaseField,scaledField,mul_div_cancel_left₀ _ ha.ne',mul_zero,cos_zero,
        sin_zero,mul_zero,add_zero,sub_right_comm,sub_self,zero_sub,neg_eq_zero] at e
      exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (neg_lt_zero.mpr hu) (j x i)) p).ne e
    rw [startAngle,ite_eq_left hk,sub_zero] at hx
    exact mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi y (by
      linarith only [(abs_le.mp hx).2,m,pi_pos]))
  rw [startAngle,ite_eq_right hk] at hx
  exact mul_neg_of_pos_of_neg (exp_pos _) (sin_neg_of_neg_of_neg_pi_lt
    (by linarith only [(abs_le.mp hx).2,m,pi_pos]) (by
      linarith only [(abs_le.mp hx).1,m,pi_pos]))

end Zitter.BoundElectron.Parity
