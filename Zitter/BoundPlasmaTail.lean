/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaPoint

/-!
# The lower bound at a critical length survives the infinite tail
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem Cloud.lower_rail (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ)
    (j : 0 < margin k a) :
    ∀ᶠ r in atTop, rail a n r ≤ trial k 1 (B (lengthAt B k n)) r := by
  let d := lengthAt B k n
  have hd : 0 < d := h.positive hk n
  have y : d < d + 1 := lt_add_one _
  obtain ⟨R,w⟩ := eventually_atTop.mp
    ((h.tail (hd.trans y)).eventually (ge_mem_nhds (half_pos j)))
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop 0,
    eventually_ge_atTop |a|] with r hr i t
  by_contra! l
  have v := (h.limit hk hd i).eventually (gt_mem_nhds l)
  obtain ⟨b,hb,q⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT y)).and
    (v.filter_mono nhdsWithin_le_nhds)).exists
  have p := hd.trans hb.1
  refine ((h.electric p).trial_spec hk le_rfl).excludes i t j (fun x hx => ?_)
    (mem_Iio.mp q).le ((h.binds hk p n).mpr hb.1)
  exact (mul_le_mul_of_nonneg_right (neg_le_neg (h.length p hb.2.le
    (i.trans_le hx))) (sq_nonneg x)).trans (w x (hr.trans hx))

/-- An entirely angular characterization, with no assumption about
normalization of an edge solution. -/
structure EdgeShot (k : ℝ) (n : ℕ) (V F : ℝ → ℝ) : Prop extends Shot k 1 V F where
  high : ∀ r, 0 < r → F r ≤ target k n r
  low : ∀ a, 0 < margin k a → ∀ᶠ r in atTop, rail a n r ≤ F r

theorem Cloud.edge (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ) :
    EdgeShot k n (B (lengthAt B k n)) (trial k 1 (B (lengthAt B k n))) :=
  ⟨(h.electric (h.positive hk n)).trial_spec hk le_rfl,
    fun _ hr => h.upper hk n hr,fun _ ha => h.lower_rail hk n ha⟩

end Zitter.BoundElectron.Parity
