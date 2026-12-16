/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ResponseShear

/-!
# Shape of a positive seed with regular endpoints

The enclosed charge and the signs of the first derivatives follow
from the seed equations. The tidal sign and a comparison between
the two radial potentials are consequences, not branch inputs.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

namespace RadialResponse

variable {s : ℝ → RadialResponse} {r : ℝ}

/-- Logarithmic slope −f'/f, extended by zero at the centre. -/
def slopeAt (s : ℝ → RadialResponse) (r : ℝ) : ℝ := -(s r).z / r / (s r).f

/-- Boundary and positivity data for the seed. The logarithmic slope
is continuous at the centre of a smooth positive radial profile.
The differential system is a separate hypothesis. -/
structure SeedEnds (s : ℝ → RadialResponse) : Prop where
  cf : ContinuousOn (fun r => (s r).f) (Ici 0)
  cp : ContinuousOn (fun r => (s r).p) (Ici 0)
  cz : ContinuousOn (fun r => (s r).z) (Ici 0)
  cb : ContinuousOn (fun r => (s r).b) (Ici 0)
  cc : ContinuousOn (fun r => (s r).c) (Ici 0)
  cw : ContinuousOn (slopeAt s) (Ici 0)
  pos : ∀ r, 0 < r → 0 < (s r).f
  fEnd : Tendsto (fun r => (s r).f) atTop (𝓝 0)
  pEnd : Tendsto (fun r => (s r).p) atTop (𝓝 0)
  bEnd : Tendsto (fun r => (s r).b) atTop (𝓝 0)

/-- A decaying test profile satisfies the endpoint requirements.
Dropping its amplitude to zero fails positivity. Neither test
profile is asserted to solve the radial system. -/
theorem seed_ends_examples :
    let test : ℝ → ℝ → RadialResponse := fun a r =>
      ⟨a / (r + 1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    SeedEnds (test 1) ∧ ¬SeedEnds (test 0) := by
  intro test
  constructor
  · constructor
    · apply continuousOn_const.div (continuousOn_id.add continuousOn_const)
      intro x hx
      change 0 ≤ x at hx
      exact ne_of_gt (by change 0 < x + 1; linarith)
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · unfold slopeAt
      simp [test, continuousOn_const]
    · intro r hr
      dsimp [test]
      positivity
    · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  · intro h
    simpa [test] using h.pos 1 (by norm_num)

variable (eq : ∀ r, 0 < r → Follows s r) (ends : SeedEnds s)

include eq in
theorem charge_derivative (hr : 0 < r) :
    HasDerivAt (fun t => t * (s t).b) (r ^ 2 * (s r).f ^ 2) r := by
  have d := unscale (u := fun t => (s t).b) hr (eq r hr).db
  apply ((hasDerivAt_id' r).fun_mul d).congr_deriv
  simp only [rate]
  field_simp
  ring

include eq ends in
theorem charge_increases : StrictMonoOn (fun t => t * (s t).b) (Ici (0:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuousOn_id.mul ends.cb)
  rw [interior_Ici]
  intro t ht
  change 0 < t at ht
  erw [(charge_derivative eq ht).deriv]
  have := ends.pos t ht
  positivity

include eq ends in
theorem positive_field (hr : 0 < r) : 0 < (s r).b := by
  have e := charge_increases eq ends (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr
  simp only [zero_mul] at e
  exact pos_of_mul_pos_right e hr.le

include eq ends in
theorem potential_decreases : StrictAntiOn (fun t => (s t).p) (Ici (0:ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) ends.cp
  rw [interior_Ici]
  intro t ht
  rw [(unscale (u := fun t => (s t).p) ht (eq t ht).dp).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (positive_field eq ends ht)) ht

include eq ends in
theorem field_below_potential (hr : 0 < r) : (s r).b ≤ (s r).p := by
  have ha : StrictAntiOn (fun t => (s t).p - (s t).b) (Ici (0:ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (ends.cp.sub ends.cb)
    rw [interior_Ici]
    intro t ht
    change 0 < t at ht
    have dh := (unscale (u := fun t => (s t).p) ht (eq t ht).dp).fun_sub
      (unscale (u := fun t => (s t).b) ht (eq t ht).db)
    erw [dh.deriv, ← sub_div]
    apply div_neg_of_neg_of_pos _ ht
    have := ends.pos t ht
    simp only [rate]
    linarith [show 0 < t ^ 2 * (s t).f ^ 2 by positivity]
  have h := ends.pEnd.sub ends.bEnd
  rw [sub_zero] at h
  apply sub_nonneg.mp
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop r] with y hy
  exact ha.antitoneOn hr.le (hr.le.trans hy) hy

include eq in
private theorem z_derivative (hr : 0 < r) :
    HasDerivAt (fun t => t * (s t).z) (r ^ 2 * (1 - 2 * (s r).p) * (s r).f) r := by
  have d := unscale (u := fun t => (s t).z) hr (eq r hr).dz
  apply ((hasDerivAt_id' r).fun_mul d).congr_deriv
  simp only [rate]
  field_simp
  ring


include eq ends in
/-- The sign of the radial derivative is forced by regularity,
positivity and decay of f. Its monotonicity is not assumed. -/
theorem seed_decreases (hr : 0 < r) : (s r).z < 0 := by
  have anti := potential_decreases eq ends
  have hc : ContinuousOn (fun t => t * (s t).z) (Ici (0:ℝ)) := continuousOn_id.mul ends.cz
  rcases le_or_gt 1 (2 * (s r).p) with hp | hp
  · obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope (fun x => x * (s x).z)
      (fun x => x ^ 2 * (1 - 2 * (s x).p) * (s x).f) hr (hc.mono Icc_subset_Ici_self)
        (fun x hx => z_derivative eq hx.1)
    have htr : (s r).p < (s t).p := anti ht.1.le hr.le ht.2
    have neg : 1 - 2 * (s t).p < 0 := by linarith
    rw [zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hr.ne'] at e
    rw [← e]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos ht.1) neg)
      (ends.pos t ht.1)
  by_contra! bad
  have hpos : StrictMonoOn (fun t => t * (s t).z) (Ici r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (hc.mono (Ici_subset_Ici.mpr hr.le))
    rw [interior_Ici]
    intro t ht
    have th := hr.trans ht
    rw [(z_derivative eq th).deriv]
    have htr : (s t).p < (s r).p := anti hr.le th.le ht
    have : 0 < 1 - 2 * (s t).p := by linarith
    have := ends.pos t th
    positivity
  have hm : StrictMonoOn (fun t => (s t).f) (Ici r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (ends.cf.mono (Ici_subset_Ici.mpr hr.le))
    rw [interior_Ici]
    intro t ht
    have th := hr.trans ht
    change r < t at ht
    have hz : r * (s r).z < t * (s t).z := hpos (mem_Ici.mpr le_rfl) ht.le ht
    have hz' := pos_of_mul_pos_right ((mul_nonneg hr.le bad).trans_lt hz) th.le
    rw [(unscale (u := fun t => (s t).f) th (eq t th).df).deriv]
    exact div_pos hz' th
  apply (ends.pos r hr).not_ge
  apply ge_of_tendsto ends.fEnd
  filter_upwards [eventually_gt_atTop r] with t ht
  exact (hm (mem_Ici.mpr le_rfl) ht.le ht).le

include eq ends in
theorem seed_shape (hr : 0 < r) :
    r ^ 2 * (s r).f ^ 2 ≤ 3 * (s r).b ∧
    (s r).b / 5 ≤ (s r).c ∧ (s r).c ≤ (s r).b / 2 := by
  have cm : ContinuousOn (fun t => t * (s t).b) (Ici 0) := continuousOn_id.mul ends.cb
  have ht := radial_tide ends.cf cm (by simp) (w := slopeAt s)
    (fun t h => div_nonneg (div_nonneg (neg_nonneg.mpr (seed_decreases eq ends h).le)
      h.le) (ends.pos t h).le)
    (fun t h => by
      apply (unscale (u := fun x => (s x).f) h (eq t h).df).congr_deriv
      simp only [slopeAt, rate]
      have := ends.pos t h
      field_simp) (fun _ => charge_derivative eq)
  have hp (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t => t ^ 3 * (s t).c) (x * (x * (s x).b)) x := by
    apply (((hasDerivAt_id' x).fun_pow 3).fun_mul
      (unscale (u := fun t => (s t).c) hx (eq x hx).dc)).congr_deriv
    simp only [rate]
    field_simp
    ring
  have bounds := radial_shell_bounds cm ends.cc (fun _ => charge_derivative eq) hp ht hr
  rw [mul_div_cancel_left₀ _ hr.ne'] at bounds
  refine ⟨?_, bounds⟩
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith [ht r hr]
end RadialResponse
end Zitter.SelfField
