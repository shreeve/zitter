/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRadial

/-!
# The lower level is attained, and the radial shape is forced
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Upper component, including the radial Jacobian factor. -/
def ground (m a r : ℝ) : ℝ := r ^ root a * exp (-(m * a) * r)

/-- Lower component with the phase fixed by the Cartesian spinor. -/
def small (m a r : ℝ) : ℝ := ratio a * ground m a r

variable {m E a r : ℝ} {V P Q : ℝ → ℝ}

theorem ground_pos (m a : ℝ) (hr : 0 < r) : 0 < ground m a r := by
  unfold ground
  positivity

theorem ground_deriv (m a : ℝ) (hr : 0 < r) :
    HasDerivAt (ground m a) ((root a / r - m * a) * ground m a r) r := by
  refine ((Real.hasDerivAt_rpow_const (p := root a) (Or.inl hr.ne')).mul
    (((hasDerivAt_id' r).const_mul (-(m * a))).exp)).congr_deriv ?_
  rw [Real.rpow_sub_one hr.ne']
  unfold ground
  ring

theorem ground_radial (m : ℝ) (ha : 0 < a) (hu : a < 1) :
    Radial m (m * root a) (point a) (ground m a) (small m a) := by
  constructor
  · intro r hr
    refine (ground_deriv m a hr).congr_deriv ?_
    unfold small point
    field_simp
    linear_combination ground m a r * ratio_left ha hu +
      m * r * ground m a r * ratio_right a
  · intro r hr
    refine ((ground_deriv m a hr).const_mul (ratio a)).congr_deriv ?_
    unfold small point
    field_simp
    linear_combination ground m a r * ratio_right a -
      m * r * ground m a r * ratio_left ha hu

theorem ground_regular (hm : 0 < m) (ha : 0 < a) (hu : a < 1) :
    Regular (ground m a) (small m a) := by
  have l : Tendsto (ground m a) (𝓝[>] 0) (𝓝 0) := by
    have c : ContinuousAt (ground m a) 0 :=
      (Real.continuousAt_rpow_const _ _ (Or.inr (root_pos ha hu).le)).mul
        (by fun_prop)
    have h : ground m a 0 = 0 := by simp [ground, Real.zero_rpow (root_pos ha hu).ne']
    simpa only [h] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) c.tendsto
  have r : Tendsto (ground m a) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (mul_pos hm ha)
  exact ⟨l, by unfold small; simpa only [mul_zero] using l.const_mul (ratio a), r,
    by unfold small; simpa only [mul_zero] using r.const_mul (ratio a),
    1, one_pos, Or.inl (ground_pos m a one_pos).ne'⟩

theorem point_bounds (ha : 0 < a) (r : ℝ) (hr : 0 < r) :
    point a r ≤ point a r ∧ point a r ≤ 0 :=
  ⟨le_rfl, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hr.le⟩

/-- Existence and exclusion in a single statement, with no energy or ansatz supplied. -/
theorem least_level (hm : 0 < m) (ha : 0 < a) (hu : a < 1) :
    IsLeast {E : ℝ | -m < E ∧ ∃ P Q, Radial m E (point a) P Q ∧ Regular P Q}
      (m * root a) := by
  refine ⟨⟨(neg_lt_zero.mpr hm).trans (mul_pos hm (root_pos ha hu)), ground m a,
    small m a, ground_radial m ha hu, ground_regular hm ha hu⟩, ?_⟩
  rintro E ⟨hE, P, Q, h, b⟩
  exact h.lower_bound b ha hu hE (point_bounds ha)

theorem wrong_energy (m : ℝ) (ha : 0 < a) (hu : a < 1) (hne : E ≠ m * root a) :
    ¬ Radial m E (point a) (ground m a) (small m a) := by
  intro h
  have t := (h.lower 1 one_pos).unique ((ground_radial m ha hu).lower 1 one_pos)
  have : (E - m * root a) * ground m a 1 = 0 := by linear_combination t
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (ground_pos m a one_pos).ne'))

private theorem constant_on_ray {F : ℝ → ℝ} (h : ∀ r, 0 < r → HasDerivAt F 0 r)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : F x = F y := by
  have c : ContinuousOn F (Ioi 0) := fun r hr => (h r hr).continuousAt.continuousWithinAt
  have d : ∀ r ∈ interior (Ioi (0 : ℝ)), HasDerivWithinAt F 0 (interior (Ioi 0)) r :=
    fun r hr => (h r (interior_subset hr)).hasDerivWithinAt
  have inc := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) c d (fun _ _ => le_rfl)
  have dec := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) c d (fun _ _ => le_rfl)
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (inc hx hy hxy) (dec hx hy hxy)
  · exact le_antisymm (dec hy hx hyx) (inc hy hx hyx)

/-- Even with an unknown potential between point Coulomb and zero, the bottom value
fixes both radial functions up to a common amplitude and fixes the potential everywhere. -/
theorem Radial.unique_floor (h : Radial m (m * root a) V P Q) (b : Regular P Q)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (hv : ∀ r, 0 < r → point a r ≤ V r ∧ V r ≤ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ r, 0 < r →
      P r = c * ground m a r ∧ Q r = c * small m a r ∧ V r = point a r := by
  have hg := h.floor_rigidity b ha hu
    ((neg_lt_zero.mpr hm).trans (mul_pos hm (root_pos ha hu))) hv le_rfl
  have d (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun t => P t / ground m a t) 0 r := by
    refine ((h.upper r hr).fun_div ((ground_radial m ha hu).upper r hr)
      (ground_pos m a hr).ne').congr_deriv ?_
    rw [(hg.2 r hr).1]
    unfold small
    by_cases hn : P r = 0
    · rw [hn]
      ring
    · rw [(hg.2 r hr).2 hn]
      ring
  let c := P 1 / ground m a 1
  have e (r : ℝ) (hr : 0 < r) : P r = c * ground m a r :=
    (div_eq_iff (ground_pos m a hr).ne').mp (constant_on_ray d hr one_pos)
  have nc : c ≠ 0 := by
    obtain ⟨r, hr, hn⟩ := b.live
    intro hc
    rw [(hg.2 r hr).1, e r hr, hc, zero_mul, mul_zero] at hn
    simp at hn
  refine ⟨c, nc, fun r hr => ⟨e r hr, ?_, (hg.2 r hr).2 ?_⟩⟩
  · rw [(hg.2 r hr).1, e r hr, small]
    ring
  · rw [e r hr]
    exact mul_ne_zero nc (ground_pos m a hr).ne'

theorem Radial.strict_floor (h : Radial m E V P Q) (b : Regular P Q)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1) (hE : -m < E)
    (hv : ∀ r, 0 < r → point a r ≤ V r ∧ V r ≤ 0)
    (hd : ∃ r, 0 < r ∧ V r ≠ point a r) : m * root a < E := by
  refine (h.lower_bound b ha hu hE hv).lt_of_ne ?_
  intro he
  subst E
  obtain ⟨c, _, hc⟩ := h.unique_floor b hm ha hu hv
  obtain ⟨r, hr, hn⟩ := hd
  exact hn (hc r hr).2.2

end Zitter.BoundElectron
