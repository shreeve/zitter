/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SourceInverse
import Zitter.SpatialLaplacian

/-!
# The Maxwell operator on a stationary direction field

Only the potential to which the operator is applied here is
stationary. Later it will be a normalized current. No condition on
the time dependence of the physical potential or the phase follows
from this assumption or is used.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}

theorem invariant_time_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Spacetime → E} (hu : Differentiable ℝ u)
    (static : ∀ z (r : ℝ), u (z + r • basis 0) = u z) (x : Spacetime) : firstD u 0 x = 0 := by
  have e := first_line hu x 0
  simp only [static] at e
  exact e.unique (hasDerivAt_const (0:ℝ) (u x))

private theorem static_strength_time (ha : ContDiff ℝ 2 a) (ht : ∀ z, firstD a 0 z = 0)
    (x : Spacetime) (j : Fin 4) : firstD (strength a 0 j) 0 x = 0 := by
  have z (k) : secondD a 0 k x = 0 := by
    rw [second_swap ha]
    have v := second_line ha x k 0
    simp only [ht] at v
    exact v.unique (hasDerivAt_const (0:ℝ) (0:Spacetime))
  have p := (first_line ((smooth_strength ha 0 j).differentiable one_ne_zero) x 0).unique
    (strength_line ha x 0 0 j)
  simp only [p,dStrength,z,Pi.zero_apply,mul_zero,sub_zero]

private theorem pd_static_component (ha : ContDiff ℝ 2 a) (j : Fin 4) (t : ℝ) (k : Fin 3)
    (y : Space) :
    pd (fun w => a (slice t w) j) k y = firstD a k.succ (slice t y) j := by
  have d := (contDiff_pi.mp ha j).differentiable (by decide)
  rw [pd_slice d]
  exact (first_line d (slice t y) k.succ).unique
    (hasDerivAt_pi.mp (first_line (ha.differentiable (by decide)) (slice t y) k.succ) j)

private theorem stationary_maxwell_sum (ha : ContDiff ℝ 2 a) (ht : ∀ z, firstD a 0 z = 0)
    (t : ℝ) (j : Fin 4) (y : Space) :
    fieldCurrent a (slice t y) j =
      -η j * ∑ k : Fin 3, pd (fun w => strength a k.succ j (slice t w)) k y := by
  have e (k : Fin 3) : η k.succ = -1 := by fin_cases k <;> rfl
  have u (k : Fin 3) : pd (fun w => strength a k.succ j (slice t w)) k y =
      firstD (strength a k.succ j) k.succ (slice t y) :=
    pd_slice ((smooth_strength ha k.succ j).differentiable one_ne_zero) _ _ _
  rw [fieldCurrent,Fin.sum_univ_succ]
  simp only [static_strength_time ha ht,mul_zero,zero_add,e,one_mul,
    Finset.sum_neg_distrib, u,neg_mul,mul_neg]

/-- Stationary time component, in the signature (+,−,−,−). -/
theorem static_field_gauss (ha : ContDiff ℝ 2 a) (ht : ∀ z, firstD a 0 z = 0)
    (t : ℝ) (y : Space) :
    spatialLaplacian (fun w => a (slice t w) 0) y = -fieldCurrent a (slice t y) 0 := by
  have e (k : Fin 3) : (fun w => strength a k.succ 0 (slice t w)) =
      pd (fun w => a (slice t w) 0) k := by
    funext w
    simp only [strength, ht, Pi.zero_apply,mul_zero,sub_zero, show η 0 = 1 from rfl,
      one_mul, pd_static_component ha]
  simp only [stationary_maxwell_sum ha ht,e,show η 0 = 1 from rfl,neg_one_mul,neg_neg]
  rfl

/-- Stationary spatial components, with no divergence gauge. -/
theorem static_field_ampere (ha : ContDiff ℝ 2 a) (ht : ∀ z, firstD a 0 z = 0)
    (t : ℝ) (j : Fin 3) (y : Space) :
    ∑ k : Fin 3, pd (fun z => pd (fun w => a (slice t w) j.succ) k z -
      pd (fun w => a (slice t w) k.succ) j z) k y = -fieldCurrent a (slice t y) j.succ := by
  have e (k : Fin 3) : η k.succ = -1 := by fin_cases k <;> rfl
  rw [stationary_maxwell_sum ha ht,e,neg_neg,one_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have u : (fun w => strength a k.succ j.succ (slice t w)) =
      fun z => -(pd (fun w => a (slice t w) j.succ) k z -
        pd (fun w => a (slice t w) k.succ) j z) := by
    funext z
    simp only [strength,e,pd_static_component ha]
    ring
  rw [u]
  unfold pd
  rw [fderiv_fun_neg]
  simp

end Zitter.SelfField
