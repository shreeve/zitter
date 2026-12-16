/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialTest

/-!
# Radial test functions approaching the capacity of a ball

A C¹ primitive has slope −g where g is continuous, supported away
from the origin, and agrees with 1/r² on an annulus. For any d > R
we make its height at least 1/d, with ∫ r² g² at most that height.
We only need the upper test bound on capacity.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

variable {R d b B L : ℝ}

private theorem annulus (hr : 0 < R) (hd : R < d) :
    ∃ b L : ℝ, R < b ∧ b < L ∧ b⁻¹ - L⁻¹ = d⁻¹ := by
  let u := (R⁻¹ - d⁻¹) / 2
  have h : d⁻¹ < R⁻¹ := (inv_lt_inv₀ (hr.trans hd) hr).mpr hd
  have u₀ : 0 < u := by unfold u; linarith
  have d₀ := hr.trans hd
  have u₁ : 0 < d⁻¹ + u := by positivity
  refine ⟨(d⁻¹+u)⁻¹, u⁻¹, ?_, ?_, by simp⟩
  · rw [lt_inv_comm₀ hr u₁]
    unfold u
    linarith
  · exact (inv_lt_inv₀ u₁ u₀).mpr (lt_add_of_pos_left _ (by positivity))

private theorem inverse_square_integral {g : ℝ → ℝ} (hg : Continuous g)
    (hb : 0 < b) (hl : b < L) (eq : ∀ t ∈ Icc b L, g t = 1 / t ^ 2) :
    (∫ t in b..L, g t) = b⁻¹ - L⁻¹ := by
  have der (x : ℝ) (hx : x ∈ uIcc b L) : HasDerivAt (fun r : ℝ => -r⁻¹) (g x) x := by
    rw [uIcc_of_le hl.le] at hx
    have hx₀ := hb.trans_le hx.1
    have h := ((hasDerivAt_id' x).inv hx₀.ne').neg
    convert h using 1
    rw [eq x hx]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (hg.intervalIntegrable _ _)]
  ring

private theorem slope_cutoff (hr : 0 < R) (hb : R < b) (hB : L < B) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ r, 0 ≤ g r) ∧ (∀ r, r^2 * g r ≤ 1) ∧
      (∀ r ∉ Ioo R B, g r = 0) ∧ (∀ r ∈ Icc b L, g r = 1/r^2) := by
  have dis : Disjoint (Ioo R B)ᶜ (Icc b L) :=
    disjoint_left.mpr fun _ h k => h ⟨hb.trans_le k.1, k.2.trans_lt hB⟩
  obtain ⟨u, hz, ho, h⟩ := exists_continuous_zero_one_of_isClosed isOpen_Ioo.isClosed_compl
    isClosed_Icc dis
  let g (r) := u r / (max R r)^2
  have eq (r) (e : r ∉ Ioo R B) : g r = 0 := by
    have hu : u r = 0 := hz e
    simp [g, hu]
  have pos (r) : 0 < max R r := lt_max_of_lt_left hr
  refine ⟨g, u.continuous.div ((continuous_const.max continuous_id).pow 2)
    (fun r => pow_ne_zero 2 (pos r).ne'), fun r => div_nonneg (h r).1 (sq_nonneg _),
    ?_, eq, ?_⟩
  · intro r
    by_cases e : r ∈ Ioo R B
    · unfold g
      rw [max_eq_right e.1.le, mul_div_cancel₀ _ (pow_ne_zero _ (hr.trans e.1).ne')]
      exact (h r).2
    · rw [eq r e, mul_zero]
      exact zero_le_one
  · intro r e
    have hu : u r = 1 := ho e
    unfold g
    rw [hu, max_eq_right (hb.le.trans e.1)]

private theorem primitive_cutoff {g : ℝ → ℝ} (hg : Continuous g)
    (hn : ∀ r, 0 ≤ g r) (hz : ∀ r ∉ Ioo R B, g r = 0) (hr : 0 < R) :
    let F (r) := ∫ t in r..B, g t
    ContDiff ℝ 1 F ∧ (∀ r, HasDerivAt F (-g r) r) ∧ (∀ r, 0 ≤ F r) ∧
    (∀ r ≤ R, F r = F 0) ∧ (∀ r, B ≤ r → F r = 0) := by
  let F (r) := ∫ t in r..B, g t
  have der (r) : HasDerivAt F (-g r) r :=
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have out (r) (h : B ≤ r) : F r = 0 := by
    refine Eq.trans (b := ∫ _ in r..B, (0:ℝ)) ?_ intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge h]
    exact fun t ht => hz t (fun e => e.2.not_ge ht.1)
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x => (der x).differentiableAt, ?_⟩, der, ?_, ?_, out⟩
  · have e : deriv F = fun r => -g r := funext fun r => (der r).deriv
    exact e.symm ▸ hg.neg
  · intro r
    rcases le_total r B with h | h
    · exact intervalIntegral.integral_nonneg h fun t _ => hn t
    · exact (out r h).ge
  · intro r h
    have z : (∫ t in r..0, g t) = 0 := by
      refine Eq.trans (b := ∫ _ in r..0, (0:ℝ)) ?_ intervalIntegral.integral_zero
      apply intervalIntegral.integral_congr
      exact fun t ht => hz t fun e => e.1.not_ge (ht.2.trans (max_le h hr.le))
    have e := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable r 0) (hg.intervalIntegrable 0 B)
    rw [z, zero_add] at e
    exact e.symm

/-- The compact radial test before division by the plateau height.
The factor of 4π for the angular integration is supplied later. -/
theorem capacity_profile (hr : 0 < R) (hd : R < d) :
    ∃ (F g : ℝ → ℝ) (B : ℝ), 0 < B ∧ ContDiff ℝ 1 F ∧ g 0 = 0 ∧
      (∀ r, HasDerivAt F (-g r) r) ∧ (∀ r, 0 ≤ F r) ∧
      (∀ r ≤ R, F r = F 0) ∧ (∀ r, B ≤ r → F r = 0) ∧
      d⁻¹ ≤ F 0 ∧ (∫ r in Ioi (0:ℝ), r^2 * (g r)^2) ≤ F 0 := by
  obtain ⟨b, L, hb, hl, e⟩ := annulus hr hd
  let B := L+1
  have lb : L < B := lt_add_one _
  have pb := ((hr.trans hb).trans hl).trans lb
  obtain ⟨g, hg, hn, h, hz, ho⟩ := slope_cutoff hr hb lb
  obtain ⟨smooth, der, pos, inside, out⟩ := primitive_cutoff hg hn hz hr
  refine ⟨fun r => ∫ t in r..B, g t, g, B, pb, smooth, hz 0 (fun h => h.1.not_ge hr.le),
    der, pos, inside, out, ?_, ?_⟩
  · rw [← e, ← inverse_square_integral hg (hr.trans hb) hl ho]
    exact intervalIntegral.integral_mono_interval (hr.trans hb).le hl.le lb.le
      (Eventually.of_forall hn) (hg.intervalIntegrable _ _)
  · have cp : HasCompactSupport g := HasCompactSupport.intro
      (isCompact_Icc (a := R) (b := B)) fun t ht => hz t (fun h => ht (Ioo_subset_Icc_self h))
    have hi : Integrable g := hg.integrable_of_hasCompactSupport cp
    have cmp (r : ℝ) : r^2 * g r ^ 2 ≤ g r := by
      rw [sq (g r), ← mul_assoc]
      exact mul_le_of_le_one_left (hn r) (h r)
    have i : Integrable (fun r => r^2 * (g r)^2) :=
      ((continuous_id.pow 2).mul (hg.pow 2)).integrable_of_hasCompactSupport (by
        simp only [sq]
        exact cp.mul_right.mul_left)
    dsimp only
    rw [intervalIntegral.integral_of_le pb.le,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := g) (s := Ioc 0 B) (fun r h' => hz r (fun k => h' ⟨hr.trans k.1, k.2.le⟩))]
    exact (integral_mono i.integrableOn hi.integrableOn cmp).trans
      (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hn) hi)

end Zitter.SelfField
