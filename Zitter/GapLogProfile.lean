/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapCrossing

/-!
# Normalization at a positive Euclidean mass crossing

Move the crossing u to t=0 with t = log(x/u) and divide M by M(u).
The value at the upper boundary then imposes a dimensionless
condition on the transformed profile and its derivative.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

/-- A log-coordinate trajectory obtained from the nonlinear equation.
Here D(t) = M(u exp t)/M(u) and N is its derivative. -/
theorem LadderGap.log_profile {a L u : ℝ} {M P : ℝ → ℝ}
    (h : LadderGap (fun _ => a) L 0 M P) (ha : 0 < a)
    (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : u ∈ Ioc 0 L) (he : M u ^ 2 = u) :
    let T := log L - log u
    ∃ D N : ℝ → ℝ, ContinuousOn D (Icc 0 T) ∧ ContinuousOn N (Icc 0 T) ∧
      D 0 = 1 ∧ N T = -D T ∧
      (∀ t ∈ Icc 0 T, D t ∈ Ioc 0 1 ∧ N t ≤ 0) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt D (N t) t) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt N (-N t - a * exp t * D t / (exp t + D t ^ 2)) t := by
  intro T
  let X (t : ℝ) := u * exp t
  let D (t : ℝ) := M (X t) / M u
  let N (t : ℝ) := P (X t) / (X t * M u)
  have hp := hu.1
  have hl := h.cutoff
  have hmu := hm u (Ioc_subset_Icc_self hu)
  have x0 : X 0 = u := by simp [X]
  have xl : X T = L := by
    dsimp [X, T]
    rw [exp_sub, exp_log hp, exp_log hl]
    field_simp
  have hs : StrictMono X := fun _ _ h' => mul_lt_mul_of_pos_left (exp_lt_exp.mpr h') hp
  have hx (t : ℝ) : 0 < X t := mul_pos hp (exp_pos t)
  have dx (t : ℝ) : HasDerivAt X (X t) t := (hasDerivAt_exp t).const_mul u
  have cx : Continuous X := by unfold X; fun_prop
  have hi : MapsTo X (Icc 0 T) (Icc 0 L) :=
    fun t ht => ⟨(hx t).le, (hs.monotone ht.2).trans_eq xl⟩
  have hi' : MapsTo X (Ioo 0 T) (Ioo 0 L) :=
    fun t ht => ⟨hx t, (hs ht.2).trans_eq xl⟩
  refine ⟨D, N, (h.mass.comp cx.continuousOn hi).div_const _,
    (h.flux.comp cx.continuousOn hi).div (cx.continuousOn.mul continuousOn_const)
      (fun t _ => (mul_pos (hx t) hmu).ne'), ?_, ?_, ?_, ?_, ?_⟩
  · unfold D
    rw [x0, div_self hmu.ne']
  · unfold N D
    rw [xl, eq_sub_of_add_eq h.uv, mul_zero, zero_sub]
    field_simp
  · intro t ht
    have ho := h.order (fun _ _ => ha.le) hm
    have htu : u ≤ X t := x0 ▸ hs.monotone ht.1
    exact ⟨⟨div_pos (hm _ (hi ht)) hmu,
      (div_le_one hmu).mpr (ho.2 (Ioc_subset_Icc_self hu) (hi ht) htu)⟩,
      div_nonpos_of_nonpos_of_nonneg (ho.1 _ (hi ht)) (mul_pos (hx _) hmu).le⟩
  · intro t ht
    have ht' := hx t
    refine (((h.dm _ (hi' ht)).comp t (dx t)).div_const (M u)).congr_deriv ?_
    dsimp [N]
    field_simp
  · intro t ht
    have ht' := hx t
    have h1 : 0 < X t + M (X t) ^ 2 := by positivity
    have h2 : 0 < exp t + (M (X t) / M u) ^ 2 := by positivity
    refine (((h.dp _ (hi' ht)).comp t (dx t)).fun_div
      ((dx t).mul_const (M u)) (mul_pos ht' hmu).ne').congr_deriv ?_
    dsimp [N, D]
    field_simp
    generalize M (X t) = y
    generalize P (X t) = p
    unfold X
    generalize M u = m at he ⊢
    rw [← he]
    ring

end Zitter.MassScale
