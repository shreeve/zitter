/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LadderGap

/-!
# Uniqueness of the positive branch at any strength

Compare the quotient of two positive profiles using their flux
Wronskian. The bulk derivative is a sum of two nonnegative terms
and the boundary contribution has the opposite sign. The zero
solution at zero source is always a separate possibility.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

private theorem zero_slope {L : ℝ} {H F : ℝ → ℝ}
    (hc : ContinuousOn H (Icc 0 L)) (hl : H L ≤ H 0)
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt H (F x) x)
    (hp : ∀ x ∈ Ioo 0 L, 0 ≤ F x) (x : ℝ) (hx : x ∈ Ioo 0 L) :
    F x = 0 := by
  have hm : MonotoneOn H (Icc 0 L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := F) (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).hasDerivWithinAt
    · rwa [interior_Icc]
  apply (hd x hx).unique
  apply (hasDerivAt_const x (H 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  have h := Ioo_subset_Icc_self ht
  have hl' := (hx.1.trans hx.2).le
  exact le_antisymm ((hm h ⟨hl', le_rfl⟩ h.2).trans hl) (hm ⟨le_rfl, hl'⟩ h h.1)

variable {a M P N Q : ℝ → ℝ} {L B : ℝ}

/-- A nonpositive boundary term gives uniqueness for general matching
conditions, including the homogeneous contact boundary. -/
theorem LadderGap.positive_comparison {C : ℝ}
    (h : LadderGap a L B M P) (g : LadderGap a L C N Q)
    (hu : (P L * N L - Q L * M L) * (M L / N L - 1) ≤ 0)
    (ha : ∀ x ∈ Ioo 0 L, 0 < a x)
    (hm : ∀ x ∈ Icc 0 L, 0 < M x) (hn : ∀ x ∈ Icc 0 L, 0 < N x) :
    EqOn M N (Icc 0 L) := by
  let W (x : ℝ) := P x * N x - Q x * M x
  let H (x : ℝ) := W x * (M x / N x - 1)
  let K (x : ℝ) := a x * x * M x * (M x + N x) / ((x + M x ^ 2) * (x + N x ^ 2))
  let F (x : ℝ) := W x ^ 2 / (x ^ 2 * N x ^ 2) + K x * (M x - N x) ^ 2
  have hc : ContinuousOn H (Icc 0 L) :=
    ((h.flux.mul g.mass).sub (g.flux.mul h.mass)).mul
      ((h.mass.div g.mass (fun t ht => (hn t ht).ne')).sub continuousOn_const)
  have hl : H L ≤ H 0 := by
    rw [show H 0 = 0 by simp [H, W, h.ir, g.ir]]
    exact hu
  have hd (x : ℝ) (hx : x ∈ Ioo 0 L) : HasDerivAt H (F x) x := by
    have hx' := hx.1
    have np := hn x (Ioo_subset_Icc_self hx)
    have du : 0 < x + M x ^ 2 := by positivity
    have dv : 0 < x + N x ^ 2 := by positivity
    have dm := h.dm x hx
    have dn := g.dm x hx
    have dw : HasDerivAt W (K x * N x * (M x - N x)) x := by
      refine (((h.dp x hx).fun_mul dn).sub ((g.dp x hx).fun_mul dm)).congr_deriv ?_
      dsimp [K]
      field_simp
      ring
    have dr : HasDerivAt (fun t => M t / N t - 1) (W x / (x ^ 2 * N x ^ 2)) x := by
      refine ((dm.fun_div dn np.ne').sub_const 1).congr_deriv ?_
      dsimp [W]
      field_simp
    refine (dw.fun_mul dr).congr_deriv ?_
    dsimp [F]
    field_simp
    ring
  have hp (x : ℝ) (hx : x ∈ Ioo 0 L) : 0 < K x := by
    have ha' := ha x hx
    have hm' := hm x (Ioo_subset_Icc_self hx)
    have hn' := hn x (Ioo_subset_Icc_self hx)
    have hx' := hx.1
    unfold K
    positivity
  have he : EqOn (fun t => M t - N t) (fun _ => 0) (Ioo 0 L) := by
    intro x hx
    have hz := zero_slope hc hl hd
      (fun t ht => add_nonneg (by positivity) (mul_nonneg (hp t ht).le (sq_nonneg _))) x hx
    change M x - N x = 0
    by_contra hne
    have hpos : 0 < F x :=
      add_pos_of_nonneg_of_pos (by positivity) (mul_pos (hp x hx) (sq_pos_of_ne_zero hne))
    exact hpos.ne' hz
  have hcl := closure_Ioo h.cutoff.ne
  have ee := ContinuousWithinAt.eqOn_const_closure (fun t ht =>
    ((h.mass.sub g.mass) t (hcl ▸ ht)).mono Ioo_subset_Icc_self) he
  rw [hcl] at ee
  exact fun t ht => sub_eq_zero.mp (ee ht)

/-- With a common nonnegative bare source and strictly positive
interaction on the open interval, there is at most one everywhere
positive profile. No upper bound on the interaction is required. -/
theorem LadderGap.positive_unique (h : LadderGap a L B M P) (g : LadderGap a L B N Q)
    (hb : 0 ≤ B) (ha : ∀ x ∈ Ioo 0 L, 0 < a x)
    (hm : ∀ x ∈ Icc 0 L, 0 < M x) (hn : ∀ x ∈ Icc 0 L, 0 < N x) :
    EqOn M N (Icc 0 L) := by
  apply h.positive_comparison g _ ha hm hn
  have hL := h.cutoff
  have nL := hn L ⟨hL.le, le_rfl⟩
  have he : (P L * N L - Q L * M L) * (M L / N L - 1) =
      -(L * B * (M L - N L) ^ 2 / N L) := by
    rw [eq_sub_of_add_eq h.uv, eq_sub_of_add_eq g.uv]
    field_simp
    ring
  rw [he]
  exact neg_nonpos.mpr (by positivity)

/-- The same linear homogeneous boundary on the two fluxes suffices,
even if the effective bare sources in the ladder equation differ. -/
theorem LadderGap.matched_unique {C r : ℝ}
    (h : LadderGap a L B M P) (g : LadderGap a L C N Q)
    (hu : P L = -r * L * M L) (hv : Q L = -r * L * N L)
    (ha : ∀ x ∈ Ioo 0 L, 0 < a x)
    (hm : ∀ x ∈ Icc 0 L, 0 < M x) (hn : ∀ x ∈ Icc 0 L, 0 < N x) :
    EqOn M N (Icc 0 L) := by
  apply h.positive_comparison g _ ha hm hn
  rw [hu, hv]
  exact le_of_eq (by ring)

end Zitter.MassScale
