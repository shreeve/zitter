/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinTest
import Zitter.SpinLimit

/-!
# A polarization bound with no symmetry hypothesis

For the dimensionless axial coordinate c(xⱼ − d) the optimal
parameter in our family of tests depends only on the magnitude
of the integrated spin. No division by the local density or by
the width is needed.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {F : Fin 3 → Space → ℝ} {P ρ : Space → ℝ} {c d a : ℝ}

theorem spin_width_test (hf : ∀ i, ContDiff ℝ 1 (F i)) (hp : Continuous P)
    (bf : ∀ i x, |F i x| ≤ ρ x) (bp : ∀ x, |P x| ≤ ρ x)
    (hc : c ≠ 0) (div : ∀ x, ∑ i, pd (F i) i x = c * P x)
    (hi : Integrable ρ) (j : Fin 3) (d : ℝ)
    (hx : Integrable (fun x => (c * (x j - d)) ^ 2 * ρ x)) (ha : 0 ≤ a) :
    a * |∫ x, F j x| ≤ (∫ x, (c * (x j - d)) ^ 2 * ρ x)/2 +
      (a - 1 + exp (-a)) * (∫ x, ρ x) := by
  let g (x : Space) := (c * (x j - d)) ^ 2/2 + (a - 1 + exp (-a))
  have e (x) : g x * ρ x = (c * (x j - d)) ^ 2 * ρ x / 2 + (a - 1 + exp (-a)) * ρ x := by
    unfold g
    ring
  have ig : Integrable (fun x => g x * ρ x) := by
    simp_rw [e]
    exact (hx.div_const _).add (hi.const_mul _)
  have i : Integrable (F j) :=
    hi.mono' (hf j).continuous.aestronglyMeasurable (Eventually.of_forall (bf j))
  have h := spin_test hf hp bf bp hc div j d (spinWeight_smooth ha)
    measurable_const (i.const_mul a) ig (fun x => by
      obtain ⟨_, h, k⟩ := spinWeight_budget ha (c * (x j - d))
      rw [abs_of_nonneg (sub_nonneg.mpr h), k]
      exact sub_le_self _ (by positivity))
  simp_rw [e] at h
  rw [integral_const_mul, abs_mul, abs_of_nonneg ha,
    integral_add (hx.div_const _) (hi.const_mul _), integral_div, integral_const_mul] at h
  exact h

/-- The density and its total are not assumed to be normalized. -/
theorem spin_width_bound (hf : ∀ i, ContDiff ℝ 1 (F i)) (hp : Continuous P)
    (bf : ∀ i x, |F i x| ≤ ρ x) (bp : ∀ x, |P x| ≤ ρ x)
    (hc : c ≠ 0) (div : ∀ x, ∑ i, pd (F i) i x = c * P x)
    (hn : 0 < ∫ x, ρ x) (j : Fin 3) (d : ℝ)
    (hx : Integrable (fun x => (c * (x j - d)) ^ 2 * ρ x)) :
    let s := |∫ x, F j x| / (∫ x, ρ x)
    let X := (∫ x, (c * (x j - d)) ^ 2 * ρ x) / (∫ x, ρ x)
    s ≤ 1 ∧ 2 * (s + (1 - s) * log (1 - s)) ≤ X ∧
      s^2 + (max (1 - X/2) 0)^2 ≤ 1 ∧ (X ≤ 1 → s < 0.81332) ∧ (s = 1 → 2 ≤ X) := by
  intro s X
  have hi := Integrable.of_integral_ne_zero hn.ne'
  have hs : 0 ≤ s := div_nonneg (abs_nonneg _) hn.le
  have hu : s ≤ 1 := by
    apply (div_le_one hn).mpr
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hi (Eventually.of_forall (bf j))
  have h (a : ℝ) (ha : 0 ≤ a) : a * s ≤ X/2 + (a - 1 + exp (-a)) := by
    have b := spin_width_test hf hp bf bp hc div hi j d hx ha
    unfold s X
    rw [← mul_div_assoc, div_right_comm, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
    exact b
  have logb := spin_log_bound hs hu h
  refine ⟨hu, logb, spin_disk_bound hs hu logb, fun b => spin_unit_cap b h, ?_⟩
  intro b
  simpa [b] using logb

end Zitter.SelfField
