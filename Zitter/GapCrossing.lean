/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapSelection

/-!
# The Euclidean mass crossing

A positive mass function for an attractive kernel decreases with
squared momentum. A bound on the infrared flux controls both whether
a crossing occurs and the initial data for ultraviolet comparison.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {a M P : ℝ → ℝ} {L B A u : ℝ}

/-- An attractive kernel and a positive mass make both the flux and
the mass nonincreasing. The flux starts at zero. -/
theorem LadderGap.order (h : LadderGap a L B M P)
    (ha : ∀ x ∈ Ioo 0 L, 0 ≤ a x) (hm : ∀ x ∈ Icc 0 L, 0 < M x) :
    (∀ x ∈ Icc 0 L, P x ≤ 0) ∧ AntitoneOn M (Icc 0 L) := by
  have hp : AntitoneOn P (Icc 0 L) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) h.flux
      (f' := fun x => -a x * x * M x / (x + M x ^ 2))
    · rw [interior_Icc]
      exact fun t ht => (h.dp t ht).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have ha' := ha t ht
      have hm' := hm t (Ioo_subset_Icc_self ht)
      have ht' := ht.1
      rw [neg_mul, neg_mul, neg_div]
      exact neg_nonpos.mpr (by positivity)
  have hf (x : ℝ) (hx : x ∈ Icc 0 L) : P x ≤ 0 :=
    (hp ⟨le_rfl, h.cutoff.le⟩ hx hx.1).trans_eq h.ir
  refine ⟨hf, ?_⟩
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) h.mass
    (f' := fun x => P x / x ^ 2)
  · rw [interior_Icc]
    exact fun t ht => (h.dm t ht).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun t ht => div_nonpos_of_nonpos_of_nonneg (hf t (Ioo_subset_Icc_self ht)) (sq_nonneg _)

/-- A bound on the integrated infrared flux using the local mass as
a lower bound at all smaller momenta. -/
theorem LadderGap.infrared (h : LadderGap a L B M P) (hA : 0 ≤ A)
    (ha : ∀ x ∈ Ioo 0 L, a x ∈ Icc 0 A) (hm : ∀ x ∈ Icc 0 L, 0 < M x)
    (hu : u ∈ Icc 0 L) : -A * u ^ 2 / 2 ≤ P u * M u := by
  have ho := (h.order (fun x hx => (ha x hx).1) hm).2
  let H (t : ℝ) := P t * M u + A * t ^ 2 / 2
  let F (t : ℝ) := -a t * t * M t / (t + M t ^ 2) * M u + A * t
  have sub : Icc 0 u ⊆ Icc 0 L := Icc_subset_Icc_right hu.2
  have im : Ioo 0 u ⊆ Ioo 0 L := Ioo_subset_Ioo_right hu.2
  have hh : MonotoneOn H (Icc 0 u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := F) (convex_Icc _ _)
    · exact ((h.flux.mono sub).mul continuousOn_const).add (by fun_prop)
    · rw [interior_Icc]
      intro t ht
      have hd := (((hasDerivAt_id' t).fun_pow 2).const_mul A).div_const 2
      apply HasDerivAt.hasDerivWithinAt
      refine (((h.dp t (im ht)).mul_const (M u)).add hd).congr_deriv ?_
      dsimp [F]
      ring
    · rw [interior_Icc]
      intro t ht
      have ht' := ht.1
      have htm := Ioo_subset_Icc_self (im ht)
      have htM := hm t htm
      have hau := ha t (im ht)
      have htu := ho htm hu ht.2.le
      have d : 0 < t + M t ^ 2 := by positivity
      unfold F
      rw [neg_mul, neg_mul, neg_div, neg_mul, neg_add_eq_sub,
        sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ d]
      calc
        _ ≤ A * t * M t * M t := by
          have ha' := hau.1
          have hm' := hm u hu
          gcongr
          exact hau.2
        _ ≤ A * t * (t + M t ^ 2) := by nlinarith [mul_nonneg hA (sq_nonneg t)]
  have he := hh ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
  dsimp [H] at he
  rw [h.ir] at he
  linarith

/-- At zero source and coefficient at most two, every strictly
positive solution defines exactly one Euclidean mass M(u) = √u. -/
theorem LadderGap.crossing (h : LadderGap a L 0 M P)
    (ha : ∀ x ∈ Ioo 0 L, a x ∈ Icc 0 2) (hm : ∀ x ∈ Icc 0 L, 0 < M x) :
    ∃! u, u ∈ Ioc 0 L ∧ M u ^ 2 = u := by
  have hl := h.cutoff
  have hub : M L ^ 2 ≤ L := by
    have hi := h.infrared (by norm_num) ha hm ⟨hl.le, le_rfl⟩
    apply le_of_mul_le_mul_left _ hl
    nlinarith only [hi, congrArg (· * M L) h.uv]
  have hp := hm 0 ⟨le_rfl, hl.le⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hl.le
    ((h.mass.pow 2).sub continuousOn_id)
    (show (0 : ℝ) ∈ Icc (M L ^ 2 - L) (M 0 ^ 2 - 0) by constructor <;> nlinarith)
  change M u ^ 2 - u = 0 at he
  have hs := hm u hu
  refine ⟨u, ⟨⟨by nlinarith, hu.2⟩, by linarith⟩, ?_⟩
  rintro t ⟨ht, et⟩
  have ht' := Ioc_subset_Icc_self ht
  have hn := hm t ht'
  have ho := (h.order (fun x hx => (ha x hx).1) hm).2
  rcases le_total t u with htu | hut
  · nlinarith [ho ht' hu htu]
  · nlinarith [ho hu ht' hut]

end Zitter.MassScale
