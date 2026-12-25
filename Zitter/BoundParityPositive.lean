/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityContact

/-!
# For an extended positive source the response is strictly negative everywhere
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem Pair.negative (h : Pair k e V F G) (v : Electric z V Z)
    (m : MonotoneOn Z (Ioi 0)) (t : ∀ x, 0 < x → 0 < phaseField k e V x (F x))
    (hr : 0 < r) : response k F G r < 0 := by
  by_contra! b
  obtain ⟨a,p,l⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h.initial
  have u : a < r := lt_of_not_ge (fun j => b.not_gt (l ⟨hr,j⟩))
  obtain ⟨s,i,q,j,y⟩ := first_contact (t := 0) p u.le (fun _ hx => h.step hx) (l ⟨p,le_rfl⟩) b
  have hs := (mem_Ioi.mp p).trans i.1
  have d : overlap k F G s < 0 := by
    refine lt_of_not_ge ?_
    intro w
    have g := w.lt_of_ne (not_both q h.pos).symm
    exact j.not_gt (div_neg_of_neg_of_pos (neg_lt_zero.mpr g) (sq_pos_of_pos hs))
  have x := h.sign v (a := 1) (by simpa using m) hs (fun z hz => by
    rcases le_total z a with c|c
    · exact (show response k F G z < 0 from l ⟨hz.1,c⟩).le
    exact y _ ⟨c,hz.2⟩)
  rw [one_mul,flux_turn _ _ _ _ _ h.pos,q,mul_zero,zero_sub] at x
  exact x.not_gt (neg_pos.mpr (mul_neg_of_pos_of_neg (t s hs) d))

/-- If the second shot also decays and the response never vanishes,
the enclosed charge must be constant. -/
theorem Pair.rigid {n m : ℕ} (h : Pair k e V F G) (v : Electric z V Z)
    (j : MonotoneOn (fun x => a * Z x) (Ioi 0)) (f : Mode k n e V F)
    (g : Mode (-k) m e V G) (p : ∀ r, 0 < r → response k F G r < 0)
    (hr : 0 < r) (i : r ≤ s) : a * Z s ≤ a * Z r := by
  by_contra! l
  have b := (h.change v j hr i (fun _ hx => (p _ (hr.trans_le hx.1)).le)).2
    (fun _ hx => p _ (hr.trans_le hx.1)) l
  have c := h.sign v j hr (fun _ hx => (p _ hx.1).le)
  apply (b.trans_le c).not_ge
  have t := (both_decay f g v).2.const_mul a
  rw [mul_zero] at t
  apply le_of_tendsto t
  filter_upwards [eventually_ge_atTop s] with x hx using
    (h.change v j (hr.trans_le i) hx (fun _ hy => (p _ ((hr.trans_le i).trans_le hy.1)).le)).1

end Zitter.BoundElectron.Parity
