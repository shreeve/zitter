/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PotentialData

/-!
# Inferring a mass with one field component

Take the curl of the potential computed from a density matrix.
The reference phase disappears and a mass coefficient remains.
This argument is local, allowing zeros of the scalar density or of
the chosen component elsewhere.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {k i j : Fin 4}

theorem strength_add_at (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (i j : Fin 4) :
    strength (a + b) i j x = strength a i j x + strength b i j x := by
  simp only [strength, firstD, fderiv_add ha hb, add_apply, Pi.add_apply]
  ring

theorem strength_const_smul_at (ha : DifferentiableAt ℝ a x) (p : ℝ) (i j : Fin 4) :
    strength (p • a) i j x = p * strength a i j x := by
  have e (l : Fin 4) : firstD (p • a) l x = p • firstD a l x :=
    (hasDerivAt_partial (ha.const_smul p) l).unique ((hasDerivAt_partial ha l).const_smul p)
  rw [strength, strength, e, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem strength_congr_at (h : a =ᶠ[𝓝 x] b) (i j : Fin 4) :
    strength a i j x = strength b i j x := by
  simp only [strength, firstD, h.fderiv_eq]

theorem scalar_component_patch (hψ : Continuous ψ)
    (hs : scalarDensity (ψ x) ≠ 0) (hk : ψ x k ≠ 0) :
    ∀ᶠ y in 𝓝 x, scalarDensity (ψ y) ≠ 0 ∧ ψ y k ≠ 0 := by
  have h := (smooth_scalar_order 2).continuous.comp hψ
  exact (h.continuousAt.eventually_ne hs).and
    ((continuous_pi_iff.mp hψ k).continuousAt.eventually_ne hk)

theorem scalar_component_exists (hs : scalarDensity (ψ x) ≠ 0) :
    ∃ k : Fin 4, ψ x k ≠ 0 := by
  by_contra! h
  have e : ψ x = 0 := funext h
  exact hs (by simp [e, scalarDensity])

/-- Each component of the measured field supplies a linear test
for m. The left side and the coefficient of m come entirely from
the unnormalized density matrix. -/
theorem chart_field (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (ha : Differentiable ℝ a) (hs : scalarDensity (ψ x) ≠ 0) (hk : ψ x k ≠ 0)
    (i j : Fin 4) :
    strength (chartPotential (densityMatrix ∘ ψ) k) i j x =
      q * strength a i j x + m * strength (massDirection ∘ densityMatrix ∘ ψ) i j x := by
  let U := massDirection ∘ densityMatrix ∘ ψ
  let z := fun y => ψ y k
  have hz : ContDiff ℝ 2 z := contDiff_pi.mp hψ k
  have dU : DifferentiableAt ℝ U x :=
    (massDirection_smooth hψ hs).differentiableAt (by decide)
  have h : chartPotential (densityMatrix ∘ ψ) k =ᶠ[𝓝 x]
      q • a + m • U + phaseGradient z := by
    filter_upwards [scalar_component_patch hψ.continuous hs hk] with y hy
    exact chartPotential_dirac eq (hψ.differentiable (by decide)) hy.1 hy.2
  rw [strength_congr_at h, strength_add_at (((ha x).const_smul q).add (dU.const_smul m))
    (phaseGradient_diff hz hk), phaseGradient_closed hz hk, add_zero,
    strength_add_at ((ha x).const_smul q) (dU.const_smul m), strength_const_smul_at (ha x),
    strength_const_smul_at dU]

/-- One nonzero curl component suffices, even on a patch where
the first-order inverse test gave no reading. -/
theorem field_component_mass (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (ha : Differentiable ℝ a) (hs : scalarDensity (ψ x) ≠ 0) (hk : ψ x k ≠ 0)
    (g : strength (massDirection ∘ densityMatrix ∘ ψ) i j x ≠ 0) :
    (strength (chartPotential (densityMatrix ∘ ψ) k) i j x - q * strength a i j x) /
      strength (massDirection ∘ densityMatrix ∘ ψ) i j x = m := by
  rw [chart_field eq hψ ha hs hk, add_sub_cancel_left, mul_div_cancel_right₀ _ g]

theorem same_matrix_data (h : densityMatrix ∘ ψ = densityMatrix ∘ φ) (y : Spacetime) :
    scalarDensity (ψ y) = scalarDensity (φ y) ∧ waveCurrent (ψ y) = waveCurrent (φ y) ∧
      ∀ l : Fin 4, ψ y l ≠ 0 ↔ φ y l ≠ 0 := by
  have k : densityMatrix (ψ y) = densityMatrix (φ y) := congrFun h y
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← massMoments_zero, ← massMoments_zero, ← density_moments, ← density_moments, k]
  · rw [← density_current, ← density_current, k]
  · have e := congrArg (fun F : M => F l l) k
    change ψ y l * star (ψ y l) = φ y l * star (φ y l) at e
    have w := congrArg (fun z : ℂ => z = 0) e
    simp only [mul_eq_zero, star_eq_zero, or_self] at w
    exact not_congr (Iff.of_eq w)

/-- The measured field difference must be the mass difference
times the curl of j/σ. No matching phase assumption is needed. -/
theorem same_matrix_field (e : DiracMatrixA m 1 q a ψ) (f : DiracMatrixA n 1 p b φ)
    (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (obs : densityMatrix ∘ ψ = densityMatrix ∘ φ) (hs : scalarDensity (ψ x) ≠ 0)
    (i j : Fin 4) :
    p * strength b i j x - q * strength a i j x =
      (m - n) * strength (massDirection ∘ densityMatrix ∘ ψ) i j x := by
  obtain ⟨l, hl⟩ := scalar_component_exists hs
  obtain ⟨s, _, r⟩ := same_matrix_data obs x
  have u := chart_field e hψ ha hs hl i j
  have v := chart_field f hφ hb (s ▸ hs) ((r l).mp hl) i j
  rw [← obs] at v
  linear_combination u - v

end Zitter.SelfField
