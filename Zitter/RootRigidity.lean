/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialLaplacian

/-!
# An integrable quantity with locally subharmonic square roots

A smooth test of the squared amplitude avoids differentiating its
square root at zeros. The test has strictly positive second
derivative as a function of the amplitude.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
variable {f g : Space → ℝ} {u : Space}
open Real

private theorem pd_chain {h h' : ℝ → ℝ} (dh : ∀ s, HasDerivAt h (h' s) s)
    (df : Differentiable ℝ f) (i : Fin 3) (u : Space) :
    pd (fun z => h (f z)) i u = h' (f u) * pd f i u := by
  have e := (dh (f u)).comp_hasFDerivAt u (df u).hasFDerivAt
  rw [pd, pd]
  erw [e.fderiv]
  rfl

theorem laplacian_chain {h h' h'' : ℝ → ℝ} (dh : ∀ s, HasDerivAt h (h' s) s)
    (dh' : ∀ s, HasDerivAt h' (h'' s) s) (hf : ContDiff ℝ 2 f) (u : Space) :
    spatialLaplacian (fun z => h (f z)) u = h' (f u) * spatialLaplacian f u +
      h'' (f u) * ∑ i, pd f i u ^ 2 := by
  have d := hf.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have dv : Differentiable ℝ h' := fun s => (dh' s).differentiableAt
  have h₁ : Differentiable ℝ (fun z => h' (f z)) := dv.comp d
  rw [spatialLaplacian, spatialLaplacian, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [funext (pd_chain dh d i), pd_product h₁ ((pd_smooth hf i).differentiable one_ne_zero),
    pd_chain dh' d]
  ring

private abbrev smoothNorm (s : ℝ) := √(1 + s^2) - 1
private abbrev slope (s : ℝ) := s / √(1 + s^2)
private abbrev curvature (s : ℝ) := 1 / (√(1 + s^2))^3

private theorem radius_derivative (s : ℝ) :
    HasDerivAt (fun r : ℝ => √(1 + r^2)) (slope s) s := by
  have h := (((hasDerivAt_id' s).pow 2).const_add 1).sqrt (by dsimp; positivity)
  convert h using 1
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat]
  unfold slope
  ring

private theorem smoothNorm_derivative (s : ℝ) : HasDerivAt smoothNorm (slope s) s :=
  (radius_derivative s).sub_const 1

private theorem slope_derivative (s : ℝ) : HasDerivAt slope (curvature s) s := by
  have h := (hasDerivAt_id' s).div (radius_derivative s) (by dsimp; positivity)
  convert h using 1
  unfold curvature slope
  have hp : 0 < √(1+s^2) := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ 1+s^2 by positivity)]

private theorem smoothNorm_rigid (hf : ContDiff ℝ 2 f) (hn : 0 ≤ f u)
    (hp : 0 ≤ spatialLaplacian f u) :
    0 ≤ spatialLaplacian (fun y => smoothNorm (f y)) u ∧
    (spatialLaplacian (fun y => smoothNorm (f y)) u = 0 →
      ∀ i, pd (fun y => smoothNorm (f y)) i u = 0) := by
  rw [laplacian_chain smoothNorm_derivative slope_derivative hf]
  have a : 0 ≤ slope (f u) * spatialLaplacian f u := by unfold slope; positivity
  have b : 0 < curvature (f u) := by unfold curvature; positivity
  have c : 0 ≤ ∑ i, pd f i u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by positivity, fun h i => ?_⟩
  have z : ∑ i, pd f i u ^ 2 = 0 := by nlinarith only [a,b,c,h]
  have w := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (pd f j u))).mp z i
    (Finset.mem_univ i)
  rw [pd_chain smoothNorm_derivative (hf.differentiable (by decide)), sq_eq_zero_iff.mp w,
    mul_zero]

/-- A nonnegative C² function with integrable square root vanishes
if, off its zero set, it is locally the square of a nonnegative
subharmonic function. Only local representatives are required. -/
theorem no_integrable_root (hf : ContDiff ℝ 2 f) (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => √(f x)))
    (patch : ∀ x, f x ≠ 0 → ∃ v : Space → ℝ, ContDiff ℝ 2 v ∧
      f =ᶠ[𝓝 x] (fun y => v y ^ 2) ∧ 0 ≤ v x ∧ 0 ≤ spatialLaplacian v x)
    (u : Space) : f u = 0 := by
  let g x := √(1 + f x) - 1
  have hg : ContDiff ℝ 2 g :=
    ((contDiff_const.add hf).sqrt (fun x => by have := hn x; dsimp; positivity)).sub contDiff_const
  have g0 (x) : 0 ≤ g x := by
    have w := Real.sqrt_le_sqrt (show 1 ≤ 1 + f x from le_add_of_nonneg_right (hn x))
    simpa only [Real.sqrt_one, g, sub_nonneg] using w
  have ig : Integrable g := by
    apply hi.mono' hg.continuous.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (g0 x)]
    unfold g
    nlinarith [Real.sq_sqrt (hn x), Real.sqrt_nonneg (f x),
      Real.sq_sqrt (show 0 ≤ 1 + f x from add_nonneg zero_le_one (hn x))]
  have local_g (x : Space) (e : f x ≠ 0) :
      0 ≤ spatialLaplacian g x ∧
        (spatialLaplacian g x = 0 → ∀ i, pd g i x = 0) := by
    obtain ⟨v,hv,r,p,w⟩ := patch x e
    have h : g =ᶠ[𝓝 x] fun z => smoothNorm (v z) := by
      filter_upwards [r] with z hz
      unfold g smoothNorm
      rw [hz]
    rw [laplacian_congr h]
    have c := smoothNorm_rigid hv p w
    refine ⟨c.1, fun a i => ?_⟩
    rw [pd, h.fderiv_eq]
    exact c.2 a i
  have ng (x : Space) : 0 ≤ spatialLaplacian g x := by
    by_cases h : ∀ᶠ y in 𝓝 x, f y = 0
    · have e : g =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [h] with z hz
        simp [g,hz]
      rw [laplacian_congr e]
      unfold spatialLaplacian pd
      simp
    exact ge_of_tendsto_of_frequently ((laplacian_continuous hg).tendsto x)
      ((not_eventually.mp h).mono fun y e => (local_g y e).1)
  have flat (x) (i) : pd g i x = 0 := by
    by_cases e : f x = 0
    · have z : g x = 0 := by simp [g,e]
      have minimum : IsLocalMin g x := Eventually.of_forall fun y => z.trans_le (g0 y)
      rw [pd, minimum.fderiv_eq_zero, zero_apply]
    exact (local_g x e).2 (laplacian_zero hg ig ng x) i
  have h := zero_of_integrable_flat (hg.differentiable (by decide)) ig flat u
  unfold g at h
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + f u from add_nonneg zero_le_one (hn u))]

end Zitter.SelfField
