/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfMode

/-!
# Exact normalization criterion

Products of linear factors are bounded on the sphere. A finite
product with no zero factor is nonzero somewhere arbitrarily
close to the origin, even when several factors vanish at the
origin itself.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {L : List (ℂ × ℂ)}

theorem hopfMode_density (L : List (ℂ × ℂ)) (m : ℝ) (z w : ℂ) (x : Spacetime) :
    waveCurrent (hopfMode L m z w x) 0 =
      (‖z‖ ^ 2 + ‖w‖ ^ 2) * (‖hopfProduct L x‖ ^ 2 * (lossDen x)⁻¹ ^ 2) := by
  rw [hopfMode, density_complex_scale, Complex.normSq_eq_norm_sq, loss_density, mul_left_comm]

/-- Squared spatial norm of one sector with coefficient one. -/
def hopfWeight (L : List (ℂ × ℂ)) : ℝ := chargeAt (hopfMode L 0 1 0) 0

theorem hopfWeight_integral (L : List (ℂ × ℂ)) :
    hopfWeight L = ∫ y, ‖hopfProduct L (slice 0 y)‖ ^ 2 * radialWeight 1 y ^ 2 := by
  rw [hopfWeight, ← profile_charge]
  simp [profile, hopfMode_density, lossDen_slice]

theorem hopfMode_charge (L : List (ℂ × ℂ)) (m : ℝ) (z w : ℂ) (t : ℝ) :
    chargeAt (hopfMode L m z w) t = (‖z‖ ^ 2 + ‖w‖ ^ 2) * hopfWeight L := by
  rw [← profile_charge, hopfWeight_integral]
  simp only [profile, hopfMode_density, hopfProduct_static L t 0, lossDen_slice,
    integral_const_mul]

theorem hopfMode_integrable (L : List (ℂ × ℂ)) (m : ℝ) (z w : ℂ) (t : ℝ) :
    Integrable (fun y => waveCurrent (hopfMode L m z w (slice t y)) 0) := by
  have i := Integrable.of_integral_ne_zero
    (radial_weight_moments.1.trans_ne (pow_ne_zero 2 pi_pos.ne'))
  have c := (current_continuous 0).comp
    ((hopfMode_smooth L m z w).continuous.comp (smooth_slice t).continuous)
  obtain ⟨b,hb⟩ := hopfProduct_bounded L
  apply (i.const_mul ((‖z‖ ^ 2 + ‖w‖ ^ 2) * b ^ 2)).mono' c.aestronglyMeasurable
  filter_upwards with y
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (density_nonneg _), hopfMode_density, lossDen_slice, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _) 2)
      (sq_nonneg _)) (by positivity)

private theorem linear_near_origin (p : ℂ × ℂ) (hp : p ≠ (0, 0)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), hopfLinear p.1 p.2 (s • basis 1) ≠ 0 := by
  by_cases h : p.2 = 0
  · have v : p.1 ≠ 0 := by
      intro e
      exact hp (Prod.ext e h)
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [hopfLinear, h, zero_mul, add_zero]
    apply mul_ne_zero v
    apply hopfU_ne_zero
    simpa [basis] using (show 0 < s from hs).ne'
  have c : Continuous (fun s : ℝ => hopfLinear p.1 p.2 (s • basis 1)) :=
    (hopfLinear_smooth _ _).continuous.comp (continuous_id.smul continuous_const)
  have e : hopfLinear p.1 p.2 ((0:ℝ) • basis 1) ≠ 0 := by
    simpa [hopfLinear, hopf_coordinate_examples.1, hopf_coordinate_examples.2.1] using h
  exact (c.continuousAt.eventually_ne e).filter_mono nhdsWithin_le_nhds

theorem hopfProduct_near_origin (hL : (0, 0) ∉ L) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), hopfProduct L (s • basis 1) ≠ 0 := by
  induction L with
  | nil => exact Eventually.of_forall fun _ => one_ne_zero
  | cons p L ih =>
    rw [List.mem_cons, not_or] at hL
    filter_upwards [linear_near_origin p (Ne.symm hL.1), ih hL.2] with s h k
    rw [hopfProduct_cons]
    exact mul_ne_zero h k

theorem hopfProduct_zero (hL : (0, 0) ∈ L) (x : Spacetime) : hopfProduct L x = 0 := by
  induction L with
  | nil => simp at hL
  | cons p L ih =>
    rw [hopfProduct_cons]
    rcases List.mem_cons.mp hL with rfl | h
    · simp [hopfLinear]
    rw [ih h, mul_zero]

theorem hopfWeight_pos_iff : 0 < hopfWeight L ↔ (0, 0) ∉ L := by
  constructor
  · intro e h
    simp [hopfWeight_integral, hopfProduct_zero h] at e
  intro hL
  let f (y : Space) := waveCurrent (hopfMode L 0 1 0 (slice 0 y)) 0
  have i : Integrable f := hopfMode_integrable _ _ _ _ _
  have c : Continuous f := (current_continuous 0).comp
    ((hopfMode_smooth L 0 1 0).continuous.comp (smooth_slice 0).continuous)
  have n (y) : 0 ≤ f y := density_nonneg _
  rw [hopfWeight, ← profile_charge]
  change 0 < ∫ y, f y
  apply lt_of_le_of_ne (integral_nonneg n)
  intro e
  have he := (integral_eq_zero_iff_of_nonneg n i).mp e.symm
  obtain ⟨s,hs⟩ := (hopfProduct_near_origin hL).exists
  let x := s • basis 1
  have tx : x 0 = 0 := by simp [x,basis]
  have k := congrFun (Measure.eq_of_ae_eq he c continuous_zero) (fun i => x i.succ)
  change waveCurrent (hopfMode L 0 1 0 (slice 0 (fun i => x i.succ))) 0 = 0 at k
  have u : slice 0 (fun i => x i.succ) = x := by rw [← tx, slice_space]
  rw [u, hopfMode_density, norm_one, norm_zero] at k
  have p := lossDen_pos x
  have b : 0 < ‖hopfProduct L x‖ := norm_pos_iff.mpr hs
  exact (ne_of_gt (by positivity)) k

theorem hopfWeight_examples :
    hopfWeight [] = Real.pi ^ 2 ∧ hopfWeight [(0, 0)] = 0 ∧ 0 < hopfWeight [(0,1),(1,0)] := by
  refine ⟨?_, ?_, hopfWeight_pos_iff.mpr (by simp)⟩
  · simpa [hopfWeight_integral, hopfProduct_nil] using radial_weight_moments.1
  simp [hopfWeight_integral, (hopfProduct_examples _).2]

end Zitter.SelfField
