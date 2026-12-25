/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityPair

/-!
# The Coulomb comparison current has zero endpoint terms
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {l : Filter ℝ}

theorem dot_lim (a : Tendsto A l (𝓝 0)) (d : Tendsto D l (𝓝 0))
    (p : Tendsto P l (𝓝 0)) (q : Tendsto Q l (𝓝 0)) :
    Tendsto (dot A D P Q) l (𝓝 0) := by
  simpa [dot] using! (a.mul p).add (d.mul q)

theorem weight_lim (k : ℝ) (a : Tendsto A l (𝓝 0)) (d : Tendsto D l (𝓝 0))
    (p : Tendsto P l (𝓝 0)) (q : Tendsto Q l (𝓝 0))
    (s : Tendsto (fun r => dot A D P Q r / r) l (𝓝 0)) :
    Tendsto (weight k A D P Q) l (𝓝 0) := by
  simpa [weight,area] using! (((a.mul q).sub (d.mul p)).div_const k).add s

theorem current_lim (k e : ℝ) (v : Electric z V Z) (i : ∀ᶠ r in l, 0 < r)
    (a : Tendsto A l (𝓝 0)) (d : Tendsto D l (𝓝 0))
    (p : Tendsto P l (𝓝 0)) (q : Tendsto Q l (𝓝 0))
    (s : Tendsto (fun r => dot A D P Q r / r) l (𝓝 0)) :
    Tendsto (current k e V Z A D P Q) l (𝓝 0) := by
  have y := small_product s (G := fun r => r * V r) (i.mono (fun _ hr => (v.bounded hr).1))
  have w := small_product (weight_lim k a d p q s) (G := Z) (i.mono (fun _ hr => (v.bounded hr).2))
  have t := ((((a.mul p).sub (d.mul q)).sub ((dot_lim a d p q).const_mul e)).add y).add w
  simp only [mul_zero,sub_zero,add_zero] at t
  refine t.congr' ?_
  filter_upwards [i] with r hr
  unfold current base
  field_simp
  ring

theorem Pair.left (h : Pair k e V F G) :
    Tendsto (fun r => overlap k F G r / r) (𝓝[>] 0) (𝓝 0) := by
  have a := h.minus.leftP
  have d := h.minus.leftQ
  have p := h.plus.leftP
  have q := h.plus.leftQ
  refine sublinear (dot_lim a d p q) (fun _ hr => dot_slope h.minus.channel h.plus.channel hr) ?_
  simpa using! ((a.mul q).add (d.mul p)).const_mul (-2)

theorem Pair.response_left (h : Pair k e V F G) :
    Tendsto (response k F G) (𝓝[>] 0) (𝓝 0) :=
  weight_lim _ h.minus.leftP h.minus.leftQ h.plus.leftP h.plus.leftQ h.left

theorem Pair.flux_left (h : Pair k e V F G) (v : Electric z V Z) :
    Tendsto (flux k e V Z F G) (𝓝[>] 0) (𝓝 0) :=
  current_lim _ _ v self_mem_nhdsWithin h.minus.leftP h.minus.leftQ h.plus.leftP h.plus.leftQ h.left

theorem both_decay {n m : ℕ} (f : Mode k n e V F) (g : Mode (-k) m e V G)
    (v : Electric z V Z) :
    Tendsto (response k F G) atTop (𝓝 0) ∧ Tendsto (flux k e V Z F G) atTop (𝓝 0) := by
  obtain ⟨_,_,a,d,_⟩ := g.reg
  obtain ⟨_,_,p,q,_⟩ := f.reg
  have t := (dot_lim a d p q).div_atTop tendsto_id
  exact ⟨weight_lim k a d p q t,current_lim k e v (eventually_gt_atTop 0) a d p q t⟩

end Zitter.BoundElectron.Parity
