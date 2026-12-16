/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FluxMonotonicity
import Zitter.SpatialMean

/-!
# Expansion of a stationary timelike unit vector

Write the vector as (f,V) with f² − |V|² = 1. Differentiating
twice and using the two static Maxwell equations gives an identity
for the derivative of div V along V. The derivative cost has
a definite sign because the tangent planes are spacelike.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f d S : Space → ℝ} {V J : Fin 3 → Space → ℝ} {x : Space} {c : ℝ}

theorem pd_three_sum (hV : ∀ k, Differentiable ℝ (V k)) (i : Fin 3) (x : Space) :
    pd (fun y => ∑ k, V k y) i x = ∑ k, pd (V k) i x := by
  rw [pd, fderiv_fun_sum (fun k _ => hV k x),sum_apply]
  rfl

theorem pd_subtract {g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) :
    pd (fun y => f y - g y) i x = pd f i x - pd g i x := by
  rw [pd,fderiv_fun_sub (hf x) (hg x)]
  rfl

theorem unit_tangent (hf : ContDiff ℝ 2 f) (hV : ∀ i, ContDiff ℝ 2 (V i))
    (unit : ∀ y, f y ^ 2 = 1 + ∑ j, V j y ^ 2)
    (k : Fin 3) (x : Space) :
    f x * pd f k x = ∑ j, V j x * pd (V j) k x := by
  have a := hf.differentiable (by decide)
  have b (j) := (hV j).differentiable (by decide)
  have e : (fun y => f y * f y) = fun y => 1 + ∑ j, V j y * V j y := by
    funext y
    simpa only [sq] using unit y
  have d (j) : Differentiable ℝ (fun y => V j y * V j y) := (b j).mul (b j)
  have p : pd (fun y => 1 + ∑ j, V j y * V j y) k x =
      pd (fun y => ∑ j, V j y * V j y) k x := by
    unfold pd
    rw [fderiv_const_add]
  have t := congrArg (fun v : Space → ℝ => pd v k x) e
  simp only [pd_product a a,p,pd_three_sum d,pd_product (b _) (b _),Finset.sum_add_distrib] at t
  linarith

/-- Spacelikeness of each derivative. The extra term on the
left forces the entire derivative to vanish in the equality case. -/
theorem unit_gradient_bound (hf : ContDiff ℝ 2 f) (hV : ∀ i, ContDiff ℝ 2 (V i))
    (unit : ∀ y, f y ^ 2 = 1 + ∑ j, V j y ^ 2)
    (k : Fin 3) (x : Space) :
    pd f k x ^ 2 ≤ (∑ j, V j x ^ 2) * ((∑ j, pd (V j) k x ^ 2) - pd f k x ^ 2) := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => V j x) (fun j => pd (V j) k x)
  rw [← unit_tangent hf hV unit, mul_pow,unit] at a
  linarith

theorem unit_curvature (hf : ContDiff ℝ 2 f) (hV : ∀ i, ContDiff ℝ 2 (V i))
    (unit : ∀ y, f y ^ 2 = 1 + ∑ j, V j y ^ 2) (x : Space) :
    f x * spatialLaplacian f x - ∑ j, V j x * spatialLaplacian (V j) x =
      ∑ k, ((∑ j, pd (V j) k x ^ 2) - pd f k x ^ 2) := by
  have a := hf.differentiable (by decide)
  have b (j) := (hV j).differentiable (by decide)
  have z (k) : f x * pd (pd f k) k x - ∑ j, V j x * pd (pd (V j) k) k x =
      (∑ j, pd (V j) k x ^ 2) - pd f k x ^ 2 := by
    have c (j) := (pd_smooth (hV j) k).differentiable one_ne_zero
    have p (j) : Differentiable ℝ (fun y => V j y * pd (V j) k y) := (b j).mul (c j)
    have h := congrArg (fun v : Space → ℝ => pd v k x) (funext (unit_tangent hf hV unit k))
    simp only [pd_product a ((pd_smooth hf k).differentiable one_ne_zero),
      pd_three_sum p,pd_product (b _) (c _),Finset.sum_add_distrib] at h
    simp only [sq]
    linarith
  simp only [← z,spatialLaplacian,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j k => V j x * pd (pd (V j) k) k x)]


theorem pd_expansion (hV : ∀ i, ContDiff ℝ 2 (V i)) (j : Fin 3) (x : Space) :
    pd (fun y => ∑ k, pd (V k) k y) j x =
      spatialLaplacian (V j) x - ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k x := by
  have a (k i) := (pd_smooth (hV k) i).differentiable one_ne_zero
  rw [pd_three_sum (fun k => a k k),spatialLaplacian,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [pd_subtract (a j k) (a k j), pd_commute (hV k) k j]
  ring

/-- Evolution of the expansion div V along V, with the same
signed source coefficient c in both static equations. -/
theorem static_expansion
    (hf : ContDiff ℝ 2 f) (hV : ∀ i, ContDiff ℝ 2 (V i))
    (unit : ∀ y, f y ^ 2 = 1 + ∑ j, V j y ^ 2)
    (gauss : ∀ y, spatialLaplacian f y = c * (S y * f y))
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * (S y * V j y))
    (x : Space) :
    ∑ j, V j x * pd (fun y => ∑ k, pd (V k) k y) j x =
      c * S x - ∑ k, ((∑ j, pd (V j) k x ^ 2) - pd f k x ^ 2) := by
  have e := unit_curvature hf hV unit x
  have t (j) : V j x * (c * (S x * V j x)) = c * S x * V j x ^ 2 := by ring
  simp only [pd_expansion hV,amp,mul_sub,t,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [gauss,Finset.sum_sub_distrib] at e
  linear_combination -e + c * S x * unit x

/-- Each summand in the expansion identity is nonnegative. -/
theorem unit_gradient_nonneg (hf : ContDiff ℝ 2 f) (hV : ∀ i, ContDiff ℝ 2 (V i))
    (unit : ∀ y, f y ^ 2 = 1 + ∑ j, V j y ^ 2) (k : Fin 3) (x : Space) :
    0 ≤ (∑ j, pd (V j) k x ^ 2) - pd f k x ^ 2 := by
  by_contra! h
  have e := unit_gradient_bound hf hV unit k x
  have hp := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ ∑ j, V j x ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _) h.le
  have z := e.trans hp
  exact h.not_ge (sub_nonneg.mpr (z.trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

theorem static_no_expansion
    (hf : ContDiff ℝ 2 f) (hV : ∀ i, ContDiff ℝ 2 (V i))
    (unit : ∀ y, f y ^ 2 = 1 + ∑ j, V j y ^ 2)
    (gauss : ∀ y, spatialLaplacian f y = c * (S y * f y))
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * (S y * V j y))
    (hS : ∀ y, 0 < S y) (sign : c ≤ 0)
    (hJ : ∀ i, ContDiff ℝ 1 (fun z => S z * V i z))
    (hi : ∀ i, Integrable (fun z => S z * V i z))
    (div : ∀ y, ∑ i, pd (fun z => S z * V i z) i y = 0) (x : Space) :
    c = 0 ∧ ∀ j k, pd (V j) k x = 0 := by
  let D (y : Space) := ∑ k, pd (V k) k y
  have hd : ContDiff ℝ 1 D := ContDiff.sum fun k _ => pd_smooth (hV k) k
  let L (y : Space) (k : Fin 3) := (∑ j, pd (V j) k y ^ 2) - pd f k y ^ 2
  have hl (y k) : 0 ≤ L y k := unit_gradient_nonneg hf hV unit k y
  have pl (y) : 0 ≤ ∑ k, L y k := Finset.sum_nonneg fun k _ => hl y k
  have w (y) : ∑ j, S y * V j y * pd D j y = S y * (c * S y - ∑ k, L y k) := by
    simp only [mul_assoc,← Finset.mul_sum, D,static_expansion hf hV unit gauss amp,L]
  have h (y) : ∑ j, S y * V j y * pd D j y ≤ 0 := by
    rw [w]
    exact mul_nonpos_of_nonneg_of_nonpos (hS y).le
      (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg sign (hS y).le).trans (pl y)))
  have p := flow_no_decrease hJ hi div hd h x
  rw [w] at p
  have u := sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (hS x).ne')
  have l := (mul_nonpos_of_nonpos_of_nonneg sign (hS x).le).antisymm (u.symm ▸ pl x)
  refine ⟨(mul_eq_zero.mp l).resolve_right (hS x).ne',fun j k => ?_⟩
  have a := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hl x i)).mp
    (u.symm.trans l) k (Finset.mem_univ _)
  have b := unit_gradient_bound hf hV unit k x
  unfold L at a
  rw [a,mul_zero] at b
  have y := Finset.single_le_sum (f := fun i => pd (V i) k x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith

end Zitter.SelfField
