/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSharp

/-!
# Integrating a square completion with a removable pole
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {R A : ℝ} {f B : ℝ → ℝ}

/-- Integrate a one-sided derivative estimate. Only the majorant needs to be
integrable. A possible exception at one interior point costs no boundary term
when the primitive is continuous there. -/
theorem split_ray {H : ℝ → ℝ} (hr : 0 < R) (hl : ContinuousWithinAt H (Ici 0) 0)
    (z : H 0 = 0) (hc : ∀ x, 0 < x → ContinuousAt H x) (ht : Tendsto H atTop (𝓝 0))
    (i : IntegrableOn B (Ioi 0))
    (d : ∀ x, 0 < x → x ≠ R → ∃ y, HasDerivAt H y x ∧ y ≤ B x) :
    0 ≤ ∫ x in Ioi (0 : ℝ), B x := by
  have c : ContinuousOn H (Ici 0) := by
    intro x hx
    rcases (mem_Ici.mp hx).eq_or_lt with rfl|h
    · exact hl
    · exact (hc x h).continuousWithinAt
  have j {u v : ℝ} (hu : 0 ≤ u) : IntegrableOn B (Icc u v) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact i.mono_set (fun _ h => hu.trans_lt h.1)
  have sub {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (sep : v ≤ R ∨ R ≤ u) :
      H v - H u ≤ ∫ x in u..v, B x := by
    have h : ∀ x ∈ Ioo u v, HasDerivAt H (deriv H x) x ∧ deriv H x ≤ B x := by
      intro x hx
      obtain ⟨y, e, l⟩ := d x (hu.trans_lt hx.1) (by rcases sep with a|a <;> grind)
      rw [e.deriv]
      exact ⟨e, l⟩
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hv
      (c.mono (fun _ hx => hu.trans hx.1))
      (fun x hx => (h x hx).1.hasDerivWithinAt) (j hu) (fun x hx => (h x hx).2)
  apply le_of_tendsto_of_tendsto ht (intervalIntegral_tendsto_integral_Ioi 0 i tendsto_id)
  filter_upwards [eventually_ge_atTop R] with r r'
  have w := sub le_rfl hr.le (Or.inl le_rfl)
  have v := sub hr.le r' (Or.inr le_rfl)
  have a : IntervalIntegrable B volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mpr (j le_rfl)
  have b : IntervalIntegrable B volume R r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le r').mpr (j hr.le)
  change H r ≤ ∫ x in (0 : ℝ)..r, B x
  rw [← intervalIntegral.integral_add_adjacent_intervals a b]
  linarith

/-- The pole is at the zero of the comparison mode. -/
def multiplier (A R r : ℝ) := A * r / (r - R)

theorem multiplier_deriv (A : ℝ) {r : ℝ} (ne : r ≠ R) :
    HasDerivAt (multiplier A R) (-A * R / (r - R) ^ 2) r := by
  refine (((hasDerivAt_id' r).const_mul A).div
    ((hasDerivAt_id' r).sub_const R) (sub_ne_zero.mpr ne)).congr_deriv ?_
  ring

/-- The vanishing at R follows later from the choice of a free normalization
of the reference wave. The quotient is continuous after multiplication by f^2. -/
theorem node_estimate (hr : 0 < R) (A : ℝ)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 0)) (ht : Tendsto f atTop (𝓝 0))
    (df : ∀ x, 0 < x → DifferentiableAt ℝ f x) (e : f R = 0)
    (i : IntegrableOn B (Ioi 0))
    (d : ∀ r, 0 < r → r ≠ R → ∃ y,
      HasDerivAt (fun x => multiplier A R x * f x ^ 2) y r ∧ y ≤ B r) :
    0 ≤ ∫ r in Ioi (0 : ℝ), B r := by
  let H := fun r => multiplier A R r * f r ^ 2
  have h0 : H 0 = 0 := by simp [H, multiplier]
  refine split_ray (H := H) hr ?_ h0 ?_ ?_ i d
  · have a : ContinuousAt (multiplier A R) 0 :=
      (multiplier_deriv A hr.ne).continuousAt
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, h0]
    simpa using (a.continuousWithinAt (s := Ioi 0)).tendsto.mul (hl.pow 2)
  · intro r r'
    by_cases t : r = R
    · subst r
      have b := (df R hr).hasDerivAt
      have s : Tendsto (slope f R) (𝓝[≠] R) (𝓝 (deriv f R)) :=
        hasDerivAt_iff_tendsto_slope.mp b
      have eq : H = fun x => A * x * slope f R x * f x := by
        funext x
        rw [slope_def_field, e, sub_zero]
        unfold H multiplier
        simp only [div_eq_mul_inv]
        ring
      rw [eq, continuousAt_iff_punctured_nhds]
      have a := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := {R}ᶜ) (a := R))).const_mul A
      simpa [e] using (a.mul s).mul (b.continuousAt.continuousWithinAt (s := {R}ᶜ)).tendsto
    · exact (multiplier_deriv A t).continuousAt.mul ((df r r').continuousAt.pow 2)
  · have a : Tendsto (fun x => x - R) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right _ (-R) tendsto_id
    have j := (tendsto_const_nhds (x := R)).div_atTop a
    have w : Tendsto (multiplier A R) atTop (𝓝 A) := by
      have k := (j.const_add 1).const_mul A
      rw [add_zero, mul_one] at k
      apply k.congr'
      filter_upwards [eventually_gt_atTop R] with r h
      change A * (1 + R / (r - R)) = multiplier A R r
      unfold multiplier
      have := sub_pos.mpr h
      field_simp
      ring
    simpa using w.mul (ht.pow 2)

end Zitter.BoundElectron
