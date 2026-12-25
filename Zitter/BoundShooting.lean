/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTrap

/-!
# An energy trapped on the entire positive ray
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z a b : ℝ} {V : ℝ → ℝ}

theorem end_value {F : ℝ → ℝ} {l u k : ℝ} (c : Continuous F)
    (hl : l ≤ u) (hk : 0 ≤ k) (a : F l ≤ k) (b : 0 ≤ F u) :
    ∃ x ∈ Icc l u, F x ∈ Icc 0 k := by
  rcases le_total 0 (F l) with h|h
  · exact ⟨l, left_mem_Icc.mpr hl, h, a⟩
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc hl c.continuousOn (show 0 ∈ Icc (F l) (F u)
    from ⟨h, b⟩)
  exact ⟨x, hx, e.symm ▸ left_mem_Icc.mpr hk⟩

theorem compact_shot (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (v : Source V)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (c : ContinuousOn V (Ioi 0))
    (ha : 0 < a) (ab : a ≤ b) :
    ∃ E ∈ Icc (m * root z) m, ∃ y : ℝ → ℝ,
      (∀ r, 0 < r → HasDerivAt y (shot m E z V r (y r)) r) ∧
      ∀ r ∈ Icc a b, y r ∈ Icc 0 (ratio z) := by
  obtain ⟨f, i, d, h⟩ := continuous_family m ha hz hu w c
  let F := fun E => f (E, 0) b
  have ht : Continuous F := (h b (ha.trans_le ab)).comp (continuous_id.prodMk continuous_const)
  have g := (ratio_pos hz).le
  have u : F (m * root z) ≤ ratio z :=
    left_barrier (m := m) (y := f (m * root z, 0)) hz hu w
      (d (m * root z, 0)) ha ab (by rw [i]; exact g)
  have l : 0 ≤ F m := right_barrier (m := m) (y := f (m, 0)) hz v
    (d (m, 0)) ha ab (by rw [i])
  obtain ⟨E, k, e⟩ := end_value ht (mul_le_of_le_one_right hm.le (root_lt_one hz hu).le) g u l
  exact ⟨E, k, f (E, 0), d _, fun _ hr => trapped_between hz hu v w (d (E, 0)) ha hr
    (by rw [i]; exact left_mem_Icc.mpr g) e⟩

theorem cover_radii (s : Finset (Ioi (0 : ℝ))) :
    ∃ a b : ℝ, 0 < a ∧ (1 : ℝ) ∈ Icc a b ∧ ∀ r ∈ s, (r : ℝ) ∈ Icc a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, ⟨le_rfl, le_rfl⟩, by simp⟩
  | @insert r s _ ih =>
    obtain ⟨a, b, ha, h, i⟩ := ih
    have q : Icc a b ⊆ Icc (min a (r : ℝ)) (max b (r : ℝ)) :=
      Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
    refine ⟨_, _, lt_min ha r.property, q h, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|u
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    exact q (i x u)

/-- Every finite set of positive radii admits trial data at radius one
keeping the ratio in the physical range there. The data lie in a compact
rectangle and each constraint is closed. This supplies one energy and
one initial value working for all radii at once. -/
theorem global_ratio (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (v : Source V)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (c : ContinuousOn V (Ioi 0)) :
    ∃ E ∈ Icc (m * root z) m, ∃ y : ℝ → ℝ,
      (∀ r, 0 < r → y r ∈ Icc 0 (ratio z)) ∧
      ∀ r, 0 < r → HasDerivAt y (ratioField m E V r (y r)) r := by
  obtain ⟨f, i, d, h⟩ := continuous_family m one_pos hz hu w c
  let S := (Icc (m * root z) m) ×ˢ Icc 0 (ratio z)
  let T := fun r : Ioi (0 : ℝ) => {x : ℝ × ℝ | f x r ∈ Icc 0 (ratio z)}
  have k : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have j (t : Ioi (0 : ℝ)) : IsClosed (T t) :=
    isClosed_Icc.preimage (h t t.property)
  have n (s : Finset (Ioi (0 : ℝ))) : (S ∩ ⋂ r ∈ s, T r).Nonempty := by
    obtain ⟨a, b, ha, r, g⟩ := cover_radii s
    obtain ⟨E, he, y, dy, u⟩ := compact_shot hm hz hu v w c ha (r.1.trans r.2)
    let x := (E, y 1)
    refine ⟨x, ⟨he, u 1 r⟩, mem_iInter₂.mpr ?_⟩
    intro t ht
    change f x t ∈ Icc 0 (ratio z)
    rw [ray_path_unique one_pos hz hu w (d x) dy (i x) t.property]
    exact u t (g t ht)
  obtain ⟨x, hx, tx⟩ := k.inter_iInter_nonempty T j n
  have u (r : ℝ) (hr : 0 < r) : f x r ∈ Icc 0 (ratio z) := mem_iInter.mp tx ⟨r, hr⟩
  refine ⟨x.1, hx.1, f x, u, fun r hr => ?_⟩
  simpa only [shot, trim_fixed (u r hr)] using d x r hr

end Zitter.BoundElectron
