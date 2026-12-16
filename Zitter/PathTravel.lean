/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfDisplacement

/-!
# Measuring the path with a spatial ruler

Integrate the Euclidean norm of the spatial tangent. An
increasing C¹ reparametrization with positive derivative
preserves the length, even when its rate is not constant.
A stop is defined using the spatial tangent alone.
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
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

variable {σ γ : ℝ → Spacetime} {s : ℝ}

/-- Magnitude of the spatial tangent in the supplied parameter. -/
def pathSpeed (γ : ℝ → Spacetime) (s : ℝ) : ℝ :=
  radius3 (fun i => deriv γ s i.succ)

/-- Spatial arclength counted with multiplicity when a path retraces.
The integral is oriented, with the length interpretation for s ≤ r
under the regularity conditions in the results below. -/
def pathTravel (γ : ℝ → Spacetime) (s r : ℝ) : ℝ :=
  ∫ t in s..r, pathSpeed γ t

/-- First zero of the spatial tangent strictly after s. -/
def FirstStop (γ : ℝ → Spacetime) (s r : ℝ) : Prop :=
  s < r ∧ pathSpeed γ r = 0 ∧ ∀ u ∈ Ioo s r, pathSpeed γ u ≠ 0

theorem pathSpeed_hopf
    (d : HasDerivAt γ (basis 0 + r • hopfUnit x) s) :
    pathSpeed γ s = |r| := by
  have p : 0 ≤ pathSpeed γ s := norm_nonneg _
  apply (sq_eq_sq₀ p (abs_nonneg _)).mp
  rw [pathSpeed, d.deriv, radius3_sq, sq_abs]
  have a (i : Fin 3) : basis 0 i.succ = 0 := by simp [basis]
  simp only [Pi.add_apply, Pi.smul_apply, a, zero_add, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, hopfUnit_length, mul_one]

theorem pathSpeed_reparam {f : ℝ → ℝ} {b : ℝ} (h : DifferentiableAt ℝ γ (f s))
    (d : HasDerivAt f b s) (p : 0 < b) :
    pathSpeed (γ ∘ f) s = pathSpeed γ (f s) * b := by
  have a : 0 ≤ pathSpeed (γ ∘ f) s := norm_nonneg _
  have w : 0 ≤ pathSpeed γ (f s) := norm_nonneg _
  apply (sq_eq_sq₀ a (mul_nonneg w p.le)).mp
  rw [pathSpeed, (h.hasDerivAt.scomp s d).deriv, radius3_sq, mul_pow, pathSpeed, radius3_sq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.sum_mul, mul_comm (b^2)]

theorem pathTravel_reparam {f f' : ℝ → ℝ}
    (h : Differentiable ℝ γ) (c : Continuous (pathSpeed γ))
    (d : ∀ s, HasDerivAt f (f' s) s) (p : ∀ s, 0 < f' s) (u : Continuous f') (s r : ℝ) :
    pathTravel (γ ∘ f) s r = pathTravel γ (f s) (f r) := by
  rw [pathTravel, pathTravel, ← intervalIntegral.integral_comp_mul_deriv
    (fun t _ => d t) u.continuousOn c]
  exact intervalIntegral.integral_congr fun t _ => pathSpeed_reparam (h _) (d t) (p t)

theorem firstStop_reparam {f f' : ℝ → ℝ}
    (h : Differentiable ℝ γ) (d : ∀ s, HasDerivAt f (f' s) s) (p : ∀ s, 0 < f' s) :
    FirstStop (γ ∘ f) s r ↔ FirstStop γ (f s) (f r) := by
  have a : StrictMono f := strictMono_of_deriv_pos (fun t => by rw [(d t).deriv]; exact p t)
  have z (t : ℝ) : pathSpeed (γ ∘ f) t = 0 ↔ pathSpeed γ (f t) = 0 := by
    rw [pathSpeed_reparam (h _) (d t) (p t), mul_eq_zero, or_iff_left (p t).ne']
  constructor
  · rintro ⟨b,e,w⟩
    refine ⟨a b,(z r).mp e,fun t ht => ?_⟩
    have m : Continuous f := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
    obtain ⟨x,_,rfl⟩ := intermediate_value_Icc b.le m.continuousOn
      (show t ∈ Icc (f s) (f r) from ⟨ht.1.le,ht.2.le⟩)
    exact (z x).not.mp (w x ⟨a.lt_iff_lt.mp ht.1,a.lt_iff_lt.mp ht.2⟩)
  rintro ⟨b,e,w⟩
  exact ⟨a.lt_iff_lt.mp b,(z r).mpr e,fun t ht =>
    (z t).not.mpr (w (f t) ⟨a ht.1,a ht.2⟩)⟩

theorem pathTravel_examples :
    let γ := fun t : ℝ => t • basis 0 + t • basis 3
    (∀ s, pathSpeed γ s = 1) ∧ pathTravel γ 0 1 = 1 ∧
    pathTravel 0 0 1 = 0 ∧ ¬FirstStop γ 0 1 := by
  intro γ
  have a (s) : HasDerivAt γ (basis 0 + (1:ℝ) • hopfUnit 0) s := by
    rw [hopfUnit_examples.1]
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (basis 0)).add
      ((hasDerivAt_id' s).smul_const (basis 3))
  have e (s) := (pathSpeed_hopf (a s)).trans abs_one
  have b (s) : pathSpeed 0 s = 0 := by
    rw [pathSpeed, radius3_zero_iff]
    ext i
    simp
  exact ⟨e, by simp [pathTravel,e], by simp [pathTravel,b],
    fun u => one_ne_zero ((e 1).symm.trans u.2.1)⟩

end Zitter.SelfField
