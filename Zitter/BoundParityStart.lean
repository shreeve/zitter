/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityEnds

/-!
# Initial sign of the response for two regular shots
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem start_positive (t : Tendsto F (𝓝[>] 0) (𝓝 0))
    (d : ∀ x, 0 < x → HasDerivAt F (G x) x) (p : ∀ᶠ x in 𝓝[>] 0, 0 < G x) :
    ∀ᶠ x in 𝓝[>] 0, 0 < F x := by
  obtain ⟨R,u,q⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp p
  have a (x : ℝ) (hx : x ∈ Ioc 0 R) : 0 ≤ F x :=
    from_left hx.1 t d (fun _ hr i => (show 0 < G _ from q ⟨hr,i.trans hx.2⟩).le)
  filter_upwards [Ioo_mem_nhdsGT u] with r hr
  refine (a _ (Ioo_subset_Ioc_self hr)).lt_of_ne ?_
  intro h
  have j : IsLocalMin F r := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx using
      h.ge.trans (a _ (Ioo_subset_Ioc_self hx))
  exact (show 0 < G r from q (Ioo_subset_Ioc_self hr)).ne' (j.hasDerivAt_eq_zero (d _ hr.1))

theorem Pair.start (h : Pair k e V F G) :
    ∀ᶠ r in 𝓝[>] 0, G r + F r ∈ Ioo (-π) 0 ∧ G r - F r ∈ Ioo 0 π := by
  obtain ⟨a,_,u,p⟩ := h.plus.origin
  obtain ⟨b,_,v,q⟩ := h.minus.origin
  simp only [startAngle,ite_eq_right h.pos.not_gt] at p
  simp only [startAngle,ite_eq_left (neg_lt_zero.mpr h.pos)] at q
  filter_upwards [p,q] with r hr hs
  obtain ⟨l,j⟩ := abs_le.mp hr
  obtain ⟨m,n⟩ := abs_le.mp hs
  constructor <;> constructor <;> linarith only [u,v,l,j,m,n]

theorem Pair.initial (h : Pair k e V F G) :
    ∀ᶠ r in 𝓝[>] 0, response k F G r < 0 := by
  have t := dot_lim h.minus.leftP h.minus.leftQ h.plus.leftP h.plus.leftQ
  have w := start_positive t (fun _ hr => h.overlap_step hr) (by
    filter_upwards [h.start] with r hr
    exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg (product_pos _ _ _ _)
      (sin_neg_of_neg_of_neg_pi_lt hr.1.2 hr.1.1)))
  have p := start_positive (F := fun x => -response k F G x) (by simpa using! h.response_left.neg)
    (fun _ hr => (h.step hr).neg) (by
      filter_upwards [w,self_mem_nhdsWithin] with r hr i
      exact neg_pos.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hr)
        (sq_pos_of_pos (mem_Ioi.mp i))))
  simpa only [neg_pos] using p

end Zitter.BoundElectron.Parity
