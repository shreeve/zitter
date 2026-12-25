/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLocalDoublet

/-!
# Right derivatives with a monotone, possibly discontinuous coefficient
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

theorem right_fall (h : HasDerivWithinAt F d (Ici a) a) (p : d < 0) (i : a < b) :
    ∃ x ∈ Ioc a b, F x < F a := by
  have t := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).mp h.Ioi_of_Ici
  obtain ⟨x,hx,y⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT i)).and
    (t.eventually (gt_mem_nhds p))).exists
  refine ⟨x,hx,?_⟩
  change slope F a x < 0 at y
  rw [slope_def_field] at y
  exact sub_neg.mp (neg_of_div_neg_left y (sub_nonneg.mpr hx.1.le))

/-- If only the monotone coefficient is allowed to change in the
right derivative, its sign still controls the increment, including
jumps and singular continuous changes. -/
theorem monotone_factor_step (i : a ≤ b) (ca : ContinuousOn A (Icc a b))
    (cw : ContinuousOn W (Icc a b)) (m : MonotoneOn Z (Icc a b))
    (w : ∀ x ∈ Icc a b, W x ≤ 0)
    (d : ∀ x ∈ Ico a b, HasDerivWithinAt (fun r => A r + W r * Z x) 0 (Ici x) x)
    (p : 0 < e) :
    A b + W b * Z b - e * b ≤ A a + W a * Z a - e * a := by
  let f := fun x y => A x + W x * Z y - e * x
  let S := {x | f x x ≤ f a a}
  have l : a ∈ S := le_refl (f a a)
  have v (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (u : x ≤ y) :
      f x y ≤ f x x ∧ f y y ≤ f y x := by
    have h := m hx hy u
    unfold f
    constructor <;> linarith only [mul_le_mul_of_nonpos_left h (w x hx),
      mul_le_mul_of_nonpos_left h (w y hy)]
  change b ∈ S
  refine mem_of_csSup_mem_of_forall_exists_gt ?_ l i ?_
  · let T := S ∩ Icc a b
    let y := sSup T
    have ht : T.Nonempty := ⟨a,l,left_mem_Icc.mpr i⟩
    have u : BddAbove T := ⟨b,fun _ h => h.2.2⟩
    have yc : y ∈ closure T := csSup_mem_closure ht u
    have ti : T ⊆ Icc a b := inter_subset_right
    have h : y ∈ Icc a b := (closure_minimal ti isClosed_Icc) yc
    have c : ContinuousOn (fun x => f x y) (Icc a b) :=
      (ca.add (cw.mul continuousOn_const)).sub (continuousOn_const.mul continuousOn_id)
    exact ContinuousWithinAt.closure_le yc ((c y h).mono ti) continuousWithinAt_const
      (fun x hx => (v x y hx.2 h (le_csSup u hx)).1.trans hx.1)
  intro x hx
  have t : HasDerivWithinAt (fun r => f r x) (-e) (Ici x) x := by
    simpa only [mul_one,zero_sub] using! (d x hx.2).sub
      ((hasDerivAt_id' x).const_mul e).hasDerivWithinAt
  obtain ⟨y,hy,j⟩ := right_fall t (neg_neg_of_pos p) hx.2.2
  have k := v x y (Ico_subset_Icc_self hx.2) ⟨hx.2.1.trans hy.1.le,hy.2⟩ hy.1.le
  exact ⟨y,k.2.trans (j.le.trans hx.1),hy⟩

theorem monotone_factor (i : a ≤ b) (ca : ContinuousOn A (Icc a b))
    (cw : ContinuousOn W (Icc a b)) (m : MonotoneOn Z (Icc a b))
    (w : ∀ x ∈ Icc a b, W x ≤ 0)
    (d : ∀ x ∈ Ico a b, HasDerivWithinAt (fun r => A r + W r * Z x) 0 (Ici x) x) :
    A b + W b * Z b ≤ A a + W a * Z a := by
  have h : ∀ᶠ e : ℝ in 𝓝[>] 0, A b + W b * Z b - e * b ≤ A a + W a * Z a - e * a := by
    filter_upwards [self_mem_nhdsWithin] with e he using monotone_factor_step i ca cw m w d he
  have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (t.mul_const b))
    (tendsto_const_nhds.sub (t.mul_const a)) h

theorem strict_factor (i : a ≤ b) (ca : ContinuousOn A (Icc a b))
    (cw : ContinuousOn W (Icc a b)) (m : MonotoneOn Z (Icc a b))
    (w : ∀ x ∈ Icc a b, W x < 0)
    (d : ∀ x ∈ Ico a b, HasDerivWithinAt (fun r => A r + W r * Z x) 0 (Ici x) x)
    (h : Z a < Z b) :
    A b + W b * Z b < A a + W a * Z a := by
  obtain ⟨y,hy,j⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr i) cw
  have c : ContinuousOn (fun x => W x - W y) (Icc a b) := cw.sub continuousOn_const
  have o := monotone_factor i ca c m (fun _ hx => sub_nonpos.mpr (j hx)) (by
    intro x hx
    have t := (d x hx).sub_const (W y * Z x)
    convert t using 1
    ext
    ring)
  linarith only [o,mul_neg_of_neg_of_pos (w y hy) (sub_pos.mpr h)]

end Zitter.BoundElectron
