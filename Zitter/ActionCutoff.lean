/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MagneticUncertainty
import Zitter.StaticPotential

/-!
# Localizing the spatial action

Only the spatial Dirac action and density occur in the majorant.
The full covariant gradient need not be integrable before starting
the cutoff argument.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

open Real
variable {χ : Spacetime → ℝ}

private theorem kinetic_product_rule (hc : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ)
    (q : ℝ) (a : Pot) (z : Spacetime) (i : Fin 4) :
    kineticColumn q a (fun y => χ y • ψ y) i z =
      χ z • kineticColumn q a ψ i z + firstD χ i z • (Complex.I • ψ z) := by
  have h := ((hc.differentiable one_ne_zero z).hasFDerivAt).smul
    (hψ.differentiable one_ne_zero z).hasFDerivAt
  unfold kineticColumn firstD
  erw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  module

private theorem spatial_product_rule (hc : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ)
    (q : ℝ) (a : Pot) (z : Spacetime) :
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => firstD χ i.succ z
    spatialAction q a (fun y => χ y • ψ y) z =
      χ z • spatialAction q a ψ z + staticAction 0 v (Complex.I • ψ z) := by
  have e (i : Fin 3) : currentMatrix i.succ = A i := by
    rw [current_entries]; fin_cases i <;> rfl
  simp only [spatialAction, kinetic_product_rule hc hψ, e, Matrix.mulVec_add,
    Matrix.mulVec_smul, Finset.sum_add_distrib, ← Finset.smul_sum, staticAction,
    zero_smul, zero_sub, neg_add, smul_neg]

/-- Charge controls the error in localizing the spatial Dirac action. -/
theorem action_cutoff (hc : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ)
    (q : ℝ) (a : Pot) (z : ℝ × Space) (bound : χ (slice z.1 z.2) ∈ Icc (0 : ℝ) 1) :
    actionDensity q a (fun y => χ y • ψ y) z ≤ 2 * actionDensity q a ψ z +
      2 * (∑ i : Fin 3, firstD χ i.succ (slice z.1 z.2) ^ 2) *
      waveCurrent (profile ψ z) 0 := by
  let x := slice z.1 z.2
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => firstD χ i.succ x
  let u := χ x • spatialAction q a ψ x
  let w := staticAction 0 v (Complex.I • ψ x)
  have cu : waveCurrent u 0 ≤ actionDensity q a ψ z := by
    unfold u
    rw [current_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left (density_nonneg _) (pow_le_one₀ bound.1 bound.2)
  have cw : waveCurrent w 0 = (∑ i : Fin 3, firstD χ i.succ x ^ 2) * waveCurrent (ψ x) 0 := by
    unfold w
    simp only [static_square, zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, zero_mul,
      sub_zero, density_imag, EuclideanSpace.real_norm_sq_eq]
    rfl
  have l : waveCurrent (u+w) 0 ≤ 2 * waveCurrent u 0 + 2 * waveCurrent w 0 := by
    have h := density_shift u w 1
    rw [one_smul] at h
    linarith only [h, columnPair_bound u w, le_abs_self (columnPair u w)]
  unfold actionDensity profile
  rw [spatial_product_rule hc hψ]
  change waveCurrent (u+w) 0 ≤ 2 * actionDensity q a ψ z +
    2 * (∑ i : Fin 3, firstD χ i.succ x ^ 2) * waveCurrent (ψ x) 0
  linarith only [l, cu, cw]


/-- A sequence that is eventually one on a neighbourhood of every
fixed event. The uniform gradient bound will dominate the action. -/
theorem spacetime_cutoffs :
    ∃ (f : ℕ → Spacetime → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ 2 (f n)) ∧ (∀ n y, f n y ∈ Icc (0:ℝ) 1) ∧
      (∀ n t, HasCompactSupport (fun x => f n (slice t x))) ∧
      (∀ n z, (∑ i : Fin 3, firstD (f n) i.succ z ^ 2) ≤ C) ∧
      ∀ z, ∀ᶠ n in atTop, f n =ᶠ[𝓝 z] 1 := by
  let b : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩
  let s (n : ℕ) := (n+1:ℝ)⁻¹
  let f (n : ℕ) (x : Spacetime) := b (s n • x)
  have p (n) : 0 < s n := by unfold s; positivity
  have u (n) : s n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have lim : Tendsto s atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have cf (n) : ContDiff ℝ 2 (f n) :=
    b.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun x : Spacetime => s n • x))
  have grad (n) (z : Spacetime) (i : Fin 4) : firstD (f n) i z = s n * firstD b i (s n • z) := by
    have h := ((b.contDiff (n := 1)).differentiable one_ne_zero (s n • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (s n))
    unfold firstD f
    erw [h.fderiv]
    simp
  have bounds (i : Fin 3) : ∃ r : ℝ, ∀ x, ‖firstD b i.succ x‖ ≤ r :=
    (b.hasCompactSupport.fderiv_apply ℝ (basis i.succ)).exists_bound_of_continuous
      (smooth_partial b.contDiff i.succ).continuous
  choose r hr using bounds
  refine ⟨f, ∑ i, r i ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _, cf,
    fun _ _ => ⟨b.nonneg, b.le_one⟩, ?_, ?_, ?_⟩
  · intro n t
    apply HasCompactSupport.intro (isCompact_closedBall (0:Space) (b.rOut / s n))
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le, div_lt_iff₀ (p n)] at hx
    have le : ‖x‖ ≤ ‖slice t x‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      have e : slice t x i.succ = x i := by fin_cases i <;> rfl
      rw [← e]
      exact norm_le_pi_norm _ _
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (p n).le, mul_comm]
    exact hx.le.trans (mul_le_mul_of_nonneg_right le (p n).le)
  · intro n z
    apply Finset.sum_le_sum
    intro i _
    rw [grad, ← sq_abs, ← Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg (p n).le]
    apply pow_le_pow_left₀ (mul_nonneg (p n).le (norm_nonneg _))
    exact (mul_le_of_le_one_left (norm_nonneg _) (u n)).trans (hr i _)
  intro z
  have h : Tendsto (fun n => s n • z) atTop (𝓝 0) := by simpa using lim.smul_const z
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ b.rIn_pos)] with n hn
  have c : Continuous (fun x : Spacetime => s n • x) := by fun_prop
  exact (b.eventuallyEq_one_of_mem_ball hn).comp_tendsto c.continuousAt

end Zitter.SelfField
