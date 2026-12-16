/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StaticEnvelope
import Zitter.StaticFlux
import Zitter.AmpereSign

/-!
# Rigidity of a normalized stationary current

For a future unit vector (f,V), a positive multiple S(f,V)
is a conserved current of finite total number. If the static
Maxwell operator of the unit vector equals any constant multiple
of that current, then V and the constant must both vanish.

The two signs use different arguments. One uses the derivative
of the expansion along a finite flow. The other uses the sign of
a correlation integral and an upper bound from Gauss's equation.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f d S : Space → ℝ} {V J : Fin 3 → Space → ℝ} {x : Space} {c : ℝ}

private theorem ampere_aligned_zero
    (hV : ∀ j, ContDiff ℝ 2 (V j))
    {C : ℝ} (hB : ∀ j z, ‖V j z‖ ≤ C) (hJ : ∀ j, ContDiff ℝ 1 (J j))
    (hi : ∀ i, Integrable (J i)) (div : ∀ y, ∑ i, pd (J i) i y = 0)
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * J j y)
    (pos : 0 ≤ c) (hS : ∀ y, 0 < S y) (align : ∀ j y, J j y = S y * V j y)
    (j : Fin 3) (x : Space) : V j x = 0 := by
  have neg := ampere_pairing_nonpos hV hB hJ hi div amp pos
  have p (k y) : 0 ≤ J k y * V k y := by
    rw [align,mul_assoc,← sq]
    exact mul_nonneg (hS y).le (sq_nonneg _)
  have u : (∫ y, J j y * V j y) ≤ 0 :=
    (Finset.single_le_sum (f := fun k => ∫ y, J k y * V k y)
      (fun k _ => integral_nonneg (p k)) (Finset.mem_univ j)).trans neg
  by_contra hx
  have h : J j x * V j x ≠ 0 := by
    rw [align]
    exact mul_ne_zero (mul_ne_zero (hS x).ne' hx) hx
  exact u.not_gt (integral_pos_of_integrable_nonneg_ne_zero (x := x)
    ((hJ j).continuous.mul (hV j).continuous)
    ((hi j).mul_bdd (hV j).continuous.aestronglyMeasurable (Eventually.of_forall (hB j)))
    (p j) h)

/-- No stationary flow with finite positive density can be
proportional, by a nonzero constant, to the Maxwell source of
its own normalized four-velocity. At zero coefficient it must
be a rest flow. No field boundary condition or symmetry in space
is assumed. -/
theorem static_current_rigidity
    (hf : ContDiff ℝ 2 f) (hV : ∀ i, ContDiff ℝ 2 (V i))
    (unit : ∀ y, f y ^ 2 = 1 + ∑ j, V j y ^ 2)
    (gauss : ∀ y, spatialLaplacian f y = c * (S y * f y))
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * (S y * V j y))
    (hS : ∀ y, 0 < S y) (hp : ∀ y, 0 ≤ f y)
    (int : Integrable (fun y => S y * f y))
    (hJ : ∀ i, ContDiff ℝ 1 (fun z => S z * V i z))
    (hi : ∀ i, Integrable (fun z => S z * V i z))
    (div : ∀ y, ∑ i, pd (fun z => S z * V i z) i y = 0) :
    c = 0 ∧ (∀ y, f y = 1) ∧ ∀ j y, V j y = 0 := by
  have v : ∀ j y, V j y = 0 := by
    rcases le_total c 0 with h|h
    · exact (static_focusing hf hV unit gauss amp hS h hJ hi div).2
    have u : Integrable (spatialLaplacian f) := by
      rw [funext gauss]
      exact int.const_mul _
    have p (y) : 0 ≤ spatialLaplacian f y := by
      rw [gauss]
      exact mul_nonneg h (mul_nonneg (hS y).le (hp y))
    obtain ⟨B,hb⟩ := subharmonic_envelope hf hp u p
    have b (j y) : ‖V j y‖ ≤ B := by
      rw [Real.norm_eq_abs]
      apply le_trans _ (hb y)
      rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs,unit]
      exact (Finset.single_le_sum (f := fun i => V i y ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ _)).trans (le_add_of_nonneg_left zero_le_one)
    exact ampere_aligned_zero hV b hJ hi div amp h hS (fun _ _ => rfl)
  have e (y) : f y = 1 :=
    (sq_eq_sq₀ (hp y) zero_le_one).mp (by simp [unit,v])
  have u := gauss 0
  rw [funext e, (laplacian_examples _).1, mul_one] at u
  exact ⟨(mul_eq_zero.mp u.symm).resolve_right (hS 0).ne',e,v⟩

end Zitter.SelfField
