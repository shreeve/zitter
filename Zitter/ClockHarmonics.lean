/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GaussCharge

/-!
# A cubic term cannot be synthesized from lower harmonics

Only an open arc is needed. The continuation argument below is
applied to finite trigonometric polynomials, never to a physical
wave or to a Maxwell field.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

private theorem cubic_slope {a b A B : ℝ}
    (h : ∀ u : ℝ, (cos u * a + sin u * b)^3 = cos u * A + sin u * B) :
    a^3 = A ∧ 3*a^2*b = B := by
  have l := (((hasDerivAt_cos 0).mul_const a).add ((hasDerivAt_sin 0).mul_const b)).pow 3
  have r := ((hasDerivAt_cos 0).mul_const A).add ((hasDerivAt_sin 0).mul_const B)
  have w := l.unique (r.congr_of_eventuallyEq (Eventually.of_forall h))
  exact ⟨by simpa using h 0, by simpa using w⟩

private theorem cubic_pure {a b A B : ℝ}
    (h : ∀ u : ℝ, (cos u * a + sin u * b)^3 = cos u * A + sin u * B) :
    a = 0 ∧ b = 0 := by
  have e (u : ℝ) : (cos u * b + sin u * (-a))^3 = cos u * B + sin u * (-A) := by
    have w := h (u + π / 2)
    rw [cos_add_pi_div_two, sin_add_pi_div_two] at w
    linear_combination w
  obtain ⟨ha, hb⟩ := cubic_slope h
  obtain ⟨hc, hd⟩ := cubic_slope e
  have x : a = 0 := by
    by_contra n
    have y : a^2 = 3*b^2 := mul_left_cancel₀ n (by linarith only [ha, hd])
    by_cases k : b = 0
    · rw [k] at y
      exact n (by nlinarith)
    have z : b^2 = 3*a^2 := mul_left_cancel₀ k (by linarith only [hb, hc])
    exact n (by nlinarith)
  refine ⟨x, ?_⟩
  rw [x] at hb
  by_contra nz
  exact pow_ne_zero 3 nz (by linarith only [hb, hc])

/-- A sum of linear times affine harmonics contains no pure
cube of a nonzero linear harmonic, even locally. -/
theorem cubic_harmonic {ι : Type*} [Fintype ι] {a b k : ℝ} (hk : k ≠ 0)
    (p q A B C : ι → ℝ)
    (h : ∀ᶠ u in 𝓝 (0 : ℝ), k * (cos u * a + sin u * b) ^ 3 =
      ∑ i, (cos u * p i + sin u * q i) * (A i + cos u * B i + sin u * C i)) :
    a = 0 ∧ b = 0 := by
  let L (u : ℝ) := k * (cos u * a + sin u * b)^3
  let R (u : ℝ) := ∑ i, (cos u * p i + sin u * q i) * (A i + cos u * B i + sin u * C i)
  have l : AnalyticOnNhd ℝ L univ := by
    unfold L
    exact analyticOnNhd_const.mul
      (((analyticOnNhd_cos.mul analyticOnNhd_const).add
        (analyticOnNhd_sin.mul analyticOnNhd_const)).pow _)
  have r : AnalyticOnNhd ℝ R univ := by
    unfold R
    exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
      ((analyticOnNhd_cos.mul analyticOnNhd_const).add
        (analyticOnNhd_sin.mul analyticOnNhd_const)).mul
      ((analyticOnNhd_const.add (analyticOnNhd_cos.mul analyticOnNhd_const)).add
        (analyticOnNhd_sin.mul analyticOnNhd_const))
  have e := l.eq_of_eventuallyEq r (show L =ᶠ[𝓝 0] R from h)
  apply cubic_pure (A := (∑ i, p i * A i) / k) (B := (∑ i, q i * A i) / k)
  intro u
  have f : R u - R (u+π) = 2 * (cos u * ∑ i, p i * A i + sin u * ∑ i, q i * A i) := by
    simp only [R, cos_add_pi, sin_add_pi, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← e, show L (u+π) = -L u by simp only [L, cos_add_pi, sin_add_pi]; ring] at f
  unfold L at f
  field_simp
  linarith only [f]

theorem pd_linear_trig {A B : Space → ℝ} (ha : Differentiable ℝ A) (hb : Differentiable ℝ B)
    (u : ℝ) (i : Fin 3) (y : Space) :
    pd (fun z => cos u * A z + sin u * B z) i y =
      cos u * pd A i y + sin u * pd B i y := by
  have e := ((ha y).hasFDerivAt.const_smul (cos u)).add
    ((hb y).hasFDerivAt.const_smul (sin u))
  unfold pd
  erw [e.fderiv]
  rfl

/-- Harmonic coefficients inherit differentiability from three
samples of the field. No spatial smoothness of the original
coefficient formulas needs to be assumed. -/
theorem harmonic_coefficients {f : ℝ → Space → ℝ} {A B C : Space → ℝ}
    (hf : ∀ u, Differentiable ℝ (f u))
    (h : ∀ᶠ u in 𝓝 0, ∀ y, f u y = A y + cos u * B y + sin u * C y) :
    Differentiable ℝ A ∧ Differentiable ℝ B ∧ Differentiable ℝ C := by
  have neg : Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0) := neg_zero (G := ℝ) ▸
    (continuous_neg.tendsto (0 : ℝ))
  obtain ⟨u, pos, hu, hv, small⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    (h.and ((neg.eventually h).and (gt_mem_nhds pi_pos)))).exists
  have c0 : cos u < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) small.le pos
  have s0 := sin_pos_of_pos_of_lt_pi pos small
  have hw (y : Space) : f 0 y = A y + B y := by simpa using h.self_of_nhds y
  have hb : Differentiable ℝ B := by
    have w : B = fun y => (2 * f 0 y - (f u y + f (-u) y)) / (2 * (1 - cos u)) := by
      funext y
      rw [hw, hu, hv, cos_neg, sin_neg]
      field_simp
      ring
    rw [w]
    fun_prop
  have hc : Differentiable ℝ C := by
    have w : C = fun y => (f u y - f (-u) y) / (2 * sin u) := by
      funext y
      rw [hu, hv, cos_neg, sin_neg]
      field_simp
      ring
    rw [w]
    fun_prop
  refine ⟨?_, hb, hc⟩
  have wa : A = fun y => f 0 y - B y := by funext y; rw [hw, add_sub_cancel_right]
  rw [wa]
  exact (hf 0).sub hb

theorem pd_affine_trig {f : ℝ → Space → ℝ} {A B C : Space → ℝ}
    (hf : ∀ u, Differentiable ℝ (f u))
    (h : ∀ᶠ u in 𝓝 0, ∀ y, f u y = A y + cos u * B y + sin u * C y) :
    ∀ᶠ u in 𝓝 0, ∀ (i : Fin 3) y, pd (f u) i y =
      pd A i y + cos u * pd B i y + sin u * pd C i y := by
  obtain ⟨ha, hb, hc⟩ := harmonic_coefficients hf h
  filter_upwards [h] with u hu i y
  have e := ((ha y).hasFDerivAt.add ((hb y).hasFDerivAt.const_smul (cos u))).add
    ((hc y).hasFDerivAt.const_smul (sin u))
  rw [funext hu]
  unfold pd
  erw [e.fderiv]
  rfl

private theorem cubic_product {S E : Space → ℝ}
    (hs : Differentiable ℝ S) (he : Differentiable ℝ E) (i : Fin 3) (y : Space) :
    S y ^ 3 * pd E i y = S y * pd (fun z => S z ^ 2 * E z) i y -
      2 * pd S i y * (S y ^ 2 * E y) := by
  have h := (((hs y).hasFDerivAt.pow 2).mul (he y).hasFDerivAt)
  unfold pd
  erw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Nat.reduceSub, pow_one]
  ring

/-- If the electric divergence is static and a harmonic squared
times each field component contains only a constant and a first
harmonic, that harmonic vanishes wherever the source is nonzero. -/
theorem gauss_harmonic {a b : Space → ℝ} {E : Fin 3 → ℝ → Space → ℝ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (he : ∀ i u, Differentiable ℝ (E i u))
    (w : ∀ i, ∃ A B C : Space → ℝ, ∀ᶠ u in 𝓝 0, ∀ y,
      (cos u * a y + sin u * b y) ^ 2 * E i u y = A y + cos u * B y + sin u * C y)
    {y : Space} {k : ℝ} (hk : k ≠ 0)
    (div : ∀ᶠ u in 𝓝 0, ∑ i, pd (E i u) i y = k) :
    a y = 0 ∧ b y = 0 := by
  choose A B C w using w
  let S (u : ℝ) (z) := cos u * a z + sin u * b z
  let W (i) (u : ℝ) (z) := S u z ^ 2 * E i u z
  have ds (u) : Differentiable ℝ (S u) :=
    (ha.const_smul (cos u)).add (hb.const_smul (sin u))
  have dw (i) (u) : Differentiable ℝ (W i u) := ((ds u).pow 2).mul (he i u)
  have g (i) := pd_affine_trig (dw i) (w i)
  let p (f : Space → ℝ) := Sum.elim (fun _ : Fin 3 => f y) (fun i => -2 * pd f i y)
  let l (f : Fin 3 → Space → ℝ) := Sum.elim (fun i => pd (f i) i y) (fun i => f i y)
  apply cubic_harmonic hk (p a) (p b) (l A) (l B) (l C)
  filter_upwards [eventually_all.mpr w, eventually_all.mpr g, div] with u hu gu divu
  rw [← divu, mul_comm, Fintype.sum_sum_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have z := cubic_product (ds u) (he i u) i y
  change S u y ^ 3 * pd (E i u) i y =
    S u y * pd (W i u) i y - 2 * pd (S u) i y * (S u y ^ 2 * E i u y) at z
  have v : S u y ^ 2 * E i u y = _ := hu i y
  rw [gu i i y, v, show pd (S u) i y = _ from pd_linear_trig ha hb u i y] at z
  simp only [p, l, Sum.elim_inl, Sum.elim_inr]
  unfold S at z
  linear_combination z

end Zitter.SelfField
