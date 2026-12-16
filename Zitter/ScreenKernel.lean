/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenPath

/-!
# From the nonlinear max kernel to the screened ratio

With x in squared mass units and W(x) = 3π/α(x), write a = 2.25/W.
In the angular max prescription J is the integral from 0 to x of
y M(y)/(y + M(y)^2). The part of M above x, including a possible
bare source, is M - a J/x. Its derivative is -a M/(x + M^2).
The coefficient in M' is a - x a', which matters even at the cutoff.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {x T : ℝ} {W H M J : ℝ → ℝ}

/-- For H(x) = -x W'(x) this is a(x) - x a'(x). -/
def screenWeight (W H : ℝ → ℝ) (x : ℝ) :=
  2.25 * (W x - H x) / W x ^ 2

/-- The upper part of the max kernel, evaluated at positive x. -/
def screenSource (W M J : ℝ → ℝ) (x : ℝ) :=
  M x - 2.25 * J x / (W x * x)

theorem screen_source_deriv (hx : 0 < x) (hw : 0 < W x)
    (dw : HasDerivAt W (-H x / x) x)
    (dm : HasDerivAt M (-screenWeight W H x * J x / x ^ 2) x)
    (dj : HasDerivAt J (x * M x / (x + M x ^ 2)) x) :
    HasDerivAt (screenSource W M J) (-(2.25 / W x) * M x / (x + M x ^ 2)) x := by
  have hp : 0 < x + M x ^ 2 := by positivity
  refine (dm.sub ((dj.const_mul 2.25).fun_div (dw.fun_mul (hasDerivAt_id' x))
    (mul_pos hw hx).ne')).congr_deriv ?_
  unfold screenWeight
  field_simp
  ring

/-- The scalar differential identity before the log change of variable. -/
private theorem ratio_deriv (hx : 0 < x) (hw : 0 < W x) (hm : 0 < M x)
    (dw : HasDerivAt W (-H x / x) x)
    (dm : HasDerivAt M (-screenWeight W H x * J x / x ^ 2) x)
    (dj : HasDerivAt J (x * M x / (x + M x ^ 2)) x) :
    HasDerivAt (fun y => 1 - screenSource W M J y / M y)
      (screenRate (W x) (H x) (x / (x + M x ^ 2)) (1 - screenSource W M J x / M x) / x)
      x := by
  have hp : 0 < x + M x ^ 2 := by positivity
  have ds := screen_source_deriv hx hw dw dm dj
  refine (((ds.fun_div dm hm.ne').const_sub 1)).congr_deriv ?_
  unfold screenSource screenRate screenWeight
  field_simp
  ring

/-- Positive profiles on the upper part of the max kernel. All physical data are
inputs. The bound on the integral up to 1 is an initial condition for this segment.
The ratio at the cutoff equals one precisely for zero bare source. -/
theorem screen_kernel (ht : 0 ≤ T) (cw : ContinuousOn W (Icc 1 (exp T)))
    (cm : ContinuousOn M (Icc 1 (exp T))) (cj : ContinuousOn J (Icc 1 (exp T)))
    (hw : ∀ x ∈ Icc 1 (exp T), 1 ≤ W x)
    (hh : ∀ x ∈ Ioo 1 (exp T), H x ∈ Icc 0 1 ∧ 1 - 6 / x ≤ H x)
    (dw : ∀ x ∈ Ioo 1 (exp T), HasDerivAt W (-H x / x) x)
    (dm : ∀ x ∈ Ioo 1 (exp T), HasDerivAt M (-screenWeight W H x * J x / x ^ 2) x)
    (dj : ∀ x ∈ Ioo 1 (exp T), HasDerivAt J (x * M x / (x + M x ^ 2)) x)
    (hm : ∀ x ∈ Icc 1 (exp T), 0 < M x)
    (h1 : M 1 ≤ 1) (hj : 0 ≤ J 1) (h0 : 2.25 * J 1 ≤ 0.05 * W 1 * M 1)
    (hu : 0 ≤ screenSource W M J (exp T)) :
    ∃ z f : ℝ → ℝ, ScreenPath T z (fun t => W (exp t)) (fun t => H (exp t)) f ∧
      (z T = 1 ↔ screenSource W M J (exp T) = 0) ∧ W 1 * z 0 = 2.25 * J 1 / M 1 := by
  let Y := screenSource W M J
  let z (x : ℝ) := 1 - Y x / M x
  let f (x : ℝ) := x / (x + M x ^ 2)
  have hl := one_le_exp ht
  have hi : MapsTo exp (Icc 0 T) (Icc 1 (exp T)) :=
    fun t h => ⟨one_le_exp h.1, exp_le_exp.mpr h.2⟩
  have ho : MapsTo exp (Ioo 0 T) (Ioo 1 (exp T)) :=
    fun t h => ⟨one_lt_exp_iff.mpr h.1, exp_lt_exp.mpr h.2⟩
  have xp (x : ℝ) (h : x ∈ Icc 1 (exp T)) : 0 < x := zero_lt_one.trans_le h.1
  have wp (x : ℝ) (h : x ∈ Icc 1 (exp T)) : 0 < W x := zero_lt_one.trans_le (hw x h)
  have jo : MonotoneOn J (Icc 1 (exp T)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => x * M x / (x + M x ^ 2)) (convex_Icc _ _) cj
    · rw [interior_Icc]
      exact fun x hx => (dj x hx).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have hp := xp x (Ioo_subset_Icc_self hx)
      have hp' := hm x (Ioo_subset_Icc_self hx)
      positivity
  have jp (x : ℝ) (h : x ∈ Icc 1 (exp T)) : 0 ≤ J x :=
    hj.trans (jo (left_mem_Icc.mpr hl) h h.1)
  have mo : AntitoneOn M (Icc 1 (exp T)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => -screenWeight W H x * J x / x ^ 2) (convex_Icc _ _) cm
    · rw [interior_Icc]
      exact fun x hx => (dm x hx).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have hc := Ioo_subset_Icc_self hx
      have hd : 0 ≤ screenWeight W H x :=
        div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
          ((hh _ hx).1.2.trans (hw _ hc)))) (sq_nonneg _)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (jp x hc)) (sq_nonneg _)
  have cy : ContinuousOn Y (Icc 1 (exp T)) :=
    cm.sub ((continuousOn_const.mul cj).div (cw.mul continuousOn_id)
      (fun x h => (mul_pos (wp x h) (xp x h)).ne'))
  have yo : AntitoneOn Y (Icc 1 (exp T)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => -(2.25 / W x) * M x / (x + M x ^ 2)) (convex_Icc _ _) cy
    · rw [interior_Icc]
      intro x hx
      have hc := Ioo_subset_Icc_self hx
      exact (screen_source_deriv (xp _ hc) (wp _ hc) (dw _ hx)
        (dm _ hx) (dj _ hx)).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have hc := Ioo_subset_Icc_self hx
      have h2 := hm _ hc
      have h3 := wp _ hc
      have h4 := xp _ hc
      rw [neg_mul, neg_div]
      exact neg_nonpos.mpr (by positivity)
  have cz : ContinuousOn z (Icc 1 (exp T)) :=
    continuousOn_const.sub (cy.div cm (fun x h => (hm _ h).ne'))
  refine ⟨fun t => z (exp t), fun t => f (exp t), ⟨ht, cw.comp continuous_exp.continuousOn hi,
    ?_, cz.comp continuous_exp.continuousOn hi, ?_, ?_, ?_, wp _ (right_mem_Icc.mpr hl),
    fun t hx => (hh _ (ho hx)).1, ?_, ?_⟩, ?_, ?_⟩
  · intro t hx
    exact ((dw _ (ho hx)).comp t (hasDerivAt_exp t)).congr_deriv (by field_simp)
  · intro t hx
    have e := ho hx
    have he := Ioo_subset_Icc_self e
    have hd := ratio_deriv (exp_pos t) (wp _ he) (hm _ he) (dw _ e) (dm _ e) (dj _ e)
    exact (hd.comp t (hasDerivAt_exp t)).congr_deriv (by
      unfold f z Y
      field_simp)
  · intro t hx
    have e := hi hx
    have h2 : 0 ≤ Y (exp t) := hu.trans (yo e (right_mem_Icc.mpr hl) e.2)
    have h3 := hm _ e
    have h4 := jp _ e
    have h5 := wp _ e
    have h6 : Y (exp t) ≤ M (exp t) := sub_le_self _ (by positivity)
    exact ⟨sub_nonneg.mpr ((div_le_one h3).mpr h6),
      sub_le_self _ (div_nonneg h2 h3.le)⟩
  · have hw' := wp _ (left_mem_Icc.mpr hl)
    have hm' := hm _ (left_mem_Icc.mpr hl)
    unfold z Y screenSource
    rw [exp_zero]
    field_simp
    linarith
  · intro t _
    exact ⟨by unfold f; positivity,
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))⟩
  · intro t hx
    have e := hi (Ioo_subset_Icc_self hx)
    have hl' := (mo (left_mem_Icc.mpr hl) e e.1).trans h1
    have hp := exp_pos t
    refine ⟨(hh _ (ho hx)).2, ?_⟩
    unfold f
    field_simp
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm _ e).le hl' 2) hp.le,
      sq_nonneg (M (exp t))]
  · have hp := hm _ (right_mem_Icc.mpr hl)
    simp [z, Y, div_eq_zero_iff, hp.ne']
  · have hp := hm _ (left_mem_Icc.mpr hl)
    have he := wp _ (left_mem_Icc.mpr hl)
    simp only [z, Y, screenSource, exp_zero]
    field_simp
    ring

end Zitter.MassScale
