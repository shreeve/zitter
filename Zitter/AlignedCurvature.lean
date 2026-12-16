/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AlignedSplit
import Zitter.GaussCharge

/-!
# Curvature on a spin-aligned patch

Differentiate the transverse Dirac equation with the covariant
momenta. After the mass terms cancel, antisymmetry removes the
field along the spin axis from the remaining constraint.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev A₁ := currentMatrix 1
private abbrev A₂ := currentMatrix 2
private abbrev A₃ := currentMatrix 3
variable {ψ φ : Spinor} {a : Pot} {q m s : ℝ} {x : Spacetime}
variable {r : ℂ}

private theorem kinetic_proportional (hψ : Differentiable ℝ ψ) (hφ : Differentiable ℝ φ)
    (h : ∀ᶠ y in 𝓝 x, ψ y = r • φ y) (q : ℝ) (a : Pot) (i : Fin 4) :
    kineticColumn q a ψ i x = r • kineticColumn q a φ i x := by
  have l : Tendsto (fun t : ℝ => x + t • basis i) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • basis i) by fun_prop).tendsto 0
  have he := (first_line hψ x i).unique
    (((first_line hφ x i).const_smul r).congr_of_eventuallyEq (l.eventually h))
  rw [kineticColumn, kineticColumn, he, h.self_of_nhds]
  module

private theorem transverse_transport (eq : DiracMatrixA m 1 q a ψ)
    (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, kineticColumn q a ψ 1 y = r • kineticColumn q a ψ 2 y) :
    (∑ i, strength a 1 i x • (currentMatrix i).mulVec (ψ x)) =
    r • ∑ i, strength a 2 i x • (currentMatrix i).mulVec (ψ x) := by
  have d := kinetic_proportional ((smooth_kineticColumn ha hψ q 1).differentiable one_ne_zero)
    ((smooth_kineticColumn ha hψ q 2).differentiable one_ne_zero) h q a
  have e := dirac_transport eq ha hψ x 1
  simp only [h.self_of_nhds, d, Matrix.mulVec_smul, ← Finset.smul_sum] at e
  rw [dirac_transport eq ha hψ x 2, smul_add, smul_comm r m, add_right_inj,
    smul_comm r Complex.I] at e
  have b := smul_right_injective Col Complex.I_ne_zero e
  simp only [mul_smul, ← Finset.smul_sum] at b
  rw [smul_comm r q] at b
  exact (smul_right_injective Col hq b).symm

private theorem curvature_reduce
    (u : Col) (h : A₂.mulVec u = -r • A₁.mulVec u)
    (d : (∑ i, strength a 1 i x • (currentMatrix i).mulVec u) =
    r • ∑ i, strength a 2 i x • (currentMatrix i).mulVec u) :
    ((strength a 1 0 x : ℂ) - r * strength a 2 0 x) • u +
    ((strength a 1 3 x : ℂ) - r * strength a 2 3 x) • A₃.mulVec u = 0 := by
  have z (i) : strength a i i x = 0 := sub_self _
  unfold A₂ A₁ at h
  rw [Fin.sum_univ_four, Fin.sum_univ_four, z, z, show currentMatrix 0 = 1 from current_entries 0,
    Matrix.one_mulVec, strength_swap a 2 1 x, h] at d
  unfold A₃
  funext i
  have e := congrFun d i
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_zero, Complex.ofReal_neg] at e ⊢
  linear_combination e

/-- Local compatibility of spin alignment with a prescribed real field,
including time-dependent fields. The longitudinal electric and magnetic
components do not enter this constraint. -/
theorem aligned_curvature (eq : DiracMatrixA m 1 q a ψ) (ha : ContDiff ℝ 1 a)
    (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0) (hs : s = 1 ∨ s = -1)
    (h : ∀ᶠ y in 𝓝 x, axialCurrent (ψ y) 3 = s * waveCurrent (ψ y) 0) :
    ((strength a 1 0 x : ℂ) - -(Complex.I * s) * strength a 2 0 x) • ψ x +
    ((strength a 1 3 x : ℂ) - -(Complex.I * s) * strength a 2 3 x) • A₃.mulVec (ψ x) = 0 := by
  have hp := h.eventually_nhds.mono fun _ hy =>
    (aligned_split eq (hψ.differentiable (by decide)) hs hy).2
  apply curvature_reduce _ _ (transverse_transport eq ha hψ hq hp)
  rw [(aligned_matrices (ψ x)).2.2.2.2.2.2.2.2, axial_extreme hs h.self_of_nhds,
    Matrix.mulVec_smul, smul_smul, neg_neg]

end Zitter.SelfField
