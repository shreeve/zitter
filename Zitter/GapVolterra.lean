/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapAverage

/-!
# A fixed point for the equation with a running average

On any finite interval the exponential change of unknown gives a
contraction with factor 1/2. The same argument handles a Lipschitz
functional of the history, including the screened equation.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

/-- A weighted causal driver can depend on the full history up to t. -/
theorem causal_volterra {F : (ℝ → ℝ) → ℝ → ℝ} {L c : ℝ} (hl : 0 < L)
    (hf : ∀ M : ℝ → ℝ, Continuous M → Continuous (F M))
    (hk : ∀ Y Z : ℝ → ℝ, Continuous Y → Continuous Z → ∀ D : ℝ, 0 ≤ D →
      ∀ t ∈ Icc 0 L, (∀ s ∈ Icc 0 t, |Y s - Z s| ≤ exp (c * s) * D) →
        |F Y t - F Z t| ≤ c / 2 * (exp (c * t) * D)) :
    ∃ Y : ℝ → ℝ, Continuous Y ∧
      ∀ x ∈ Icc 0 L, Y x = 1 + ∫ t in (0 : ℝ)..x, F Y t := by
  let Y (f : C(Icc 0 L, ℝ)) (t : ℝ) := exp (c * t) * f.IccExtend hl.le t
  have cy (f : C(Icc 0 L, ℝ)) : Continuous (Y f) := by unfold Y; fun_prop
  let U (f : C(Icc 0 L, ℝ)) (t : ℝ) := F (Y f) t
  have cu (f : C(Icc 0 L, ℝ)) : Continuous (U f) := hf _ (cy f)
  let V (f : C(Icc 0 L, ℝ)) (x : ℝ) := 1 + ∫ t in (0 : ℝ)..x, U f t
  have cv (f : C(Icc 0 L, ℝ)) : Continuous (V f) := by
    apply continuous_const.add
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun _ => U f) (by unfold Function.uncurry; exact (cu f).comp continuous_snd)
      continuous_id
  let T : C(Icc 0 L, ℝ) → C(Icc 0 L, ℝ) := fun f =>
    ⟨fun x => V f x / exp (c * x), ((cv f).comp continuous_subtypeVal).div
      (by fun_prop) (fun x => (exp_pos _).ne')⟩
  have ht : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    have hd := dist_nonneg (x := f) (y := g)
    have hfg (t : ℝ) : |Y f t - Y g t| ≤ exp (c * t) * dist f g := by
      have e := ContinuousMap.dist_apply_le_dist (f := f) (g := g) (projIcc 0 L hl.le t)
      rw [Real.dist_eq] at e
      unfold Y
      rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left e (exp_pos _).le
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro x
    have hu (t : ℝ) (he : t ∈ Icc (0 : ℝ) x) :
        |U f t - U g t| ≤ c / 2 * (exp (c * t) * dist f g) := by
      exact hk _ _ (cy f) (cy g) _ hd t ⟨he.1, he.2.trans x.property.2⟩ (fun s _ => hfg s)
    have h := gap_integral_bound (cu f) (cu g) hd x.property.1 hu
    rw [Real.dist_eq]
    change |V f x / exp (c * x) - V g x / exp (c * x)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _)]
    unfold V
    rw [add_sub_add_left_eq_sub]
    push_cast
    linarith
  let f := ContractingWith.fixedPoint T ht
  have he : T f = f := ht.fixedPoint_isFixedPt
  refine ⟨Y f, cy f, ?_⟩
  intro x hx
  have hh := congrArg (fun g : C(Icc 0 L, ℝ) => g ⟨x, hx⟩) he
  change V f x / exp (c * x) = f ⟨x, hx⟩ at hh
  change exp (c * x) * IccExtend hl.le f x = V f x
  rw [IccExtend_of_mem _ _ hx, ← hh]
  field_simp

/-- Solve Y(x) = 1 + ∫₀ˣ F(t, average Y(t)) dt on a finite interval.
Outside that interval we only ask for a continuous extension. -/
theorem gap_volterra {F : ℝ → ℝ → ℝ} {L c : ℝ} (hl : 0 < L) (hc : 0 < c)
    (hf : ∀ M : ℝ → ℝ, Continuous M → Continuous fun t => F t (M t))
    (hk : ∀ t ∈ Icc 0 L, ∀ u v, |F t u - F t v| ≤ c / 2 * |u - v|) :
    ∃ Y : ℝ → ℝ, Continuous Y ∧
      ∀ x ∈ Icc 0 L, Y x = 1 + ∫ t in (0 : ℝ)..x, F t (gapAverage Y t) := by
  refine causal_volterra (c := c) (F := fun Y t => F t (gapAverage Y t)) hl
    (fun Y hy => hf _ (gapAverage_continuous hy)) ?_
  intro Y Z hy hz D hd t ht h
  exact (hk _ ht _ _).trans (mul_le_mul_of_nonneg_left
    (gapAverage_bound hy hz hc.le hd ht.1 h) (by positivity))

end Zitter.MassScale
