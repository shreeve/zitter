/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialColumn

/-!
# The local algebra of a fully aligned Dirac column

With both signs of the axial z projection, saturation is an eigenspace
condition. In this eigenspace the two transverse velocity matrices act
by the same map up to a quarter turn in the complex plane.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
private abbrev S₃ := axialMatrix 3
private abbrev A₁ := currentMatrix 1
private abbrev A₂ := currentMatrix 2
private abbrev A₃ := currentMatrix 3
variable {ψ : Spinor} {x : Spacetime}
variable {s : ℝ} {u : Col} {r : ℂ}

private theorem sigma_entries (u : Col) : S₃.mulVec u = sigmaZ u := by
  unfold S₃
  rw [axialMatrix, ← Matrix.mulVec_mulVec, current_entries]
  funext i
  fin_cases i <;> simp [chiralityMatrix, A, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, sigmaZ]

/-- Sharp axial projection means that both two-component blocks occupy
the same spin eigenspace. This holds even at a zero of the wave. -/
theorem axial_extreme (hs : s = 1 ∨ s = -1) (h : axialCurrent u 3 = s * waveCurrent u 0) :
    S₃.mulVec u = (s : ℂ) • u := by
  rw [sigma_entries]
  rw [axial_z] at h
  norm_num [spinProjection, sigmaZ, waveCurrent, dotProduct, Fin.sum_univ_four,
    Complex.mul_re] at h
  rcases hs with rfl | rfl
  · have a : u 1 = 0 := Complex.ext (by simp only [Complex.zero_re]; nlinarith)
      (by simp only [Complex.zero_im]; nlinarith)
    have b : u 3 = 0 := Complex.ext (by simp only [Complex.zero_re]; nlinarith)
      (by simp only [Complex.zero_im]; nlinarith)
    funext i
    fin_cases i <;> simp [sigmaZ, a, b]
  have a : u 0 = 0 := Complex.ext (by simp only [Complex.zero_re]; nlinarith)
    (by simp only [Complex.zero_im]; nlinarith)
  have b : u 2 = 0 := Complex.ext (by simp only [Complex.zero_re]; nlinarith)
    (by simp only [Complex.zero_im]; nlinarith)
  funext i
  fin_cases i <;> simp [sigmaZ, a, b]

/-- The spin and velocity actions needed to split the Dirac equation. -/
theorem aligned_matrices (u : Col) :
    A₁.mulVec (A₁.mulVec u) = u ∧ A₃.mulVec (A₃.mulVec u) = u ∧
    β₀.mulVec (β₀.mulVec u) = u ∧
    A₃.mulVec (β₀.mulVec u) = -β₀.mulVec (A₃.mulVec u) ∧
    S₃.mulVec (β₀.mulVec u) = β₀.mulVec (S₃.mulVec u) ∧
    S₃.mulVec (A₃.mulVec u) = A₃.mulVec (S₃.mulVec u) ∧
    S₃.mulVec (A₁.mulVec u) = -A₁.mulVec (S₃.mulVec u) ∧
    S₃.mulVec (A₂.mulVec u) = -A₂.mulVec (S₃.mulVec u) ∧
    A₂.mulVec u = Complex.I • A₁.mulVec (S₃.mulVec u) := by
  simp only [sigma_entries, A₁, A₂, A₃, current_entries]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [β₀, CorrelationCircle.B, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, sigmaZ] <;> ring

/-- On an open patch with a fixed matrix eigenvalue, every covariant
momentum has that same eigenvalue. -/
theorem kinetic_eigen (hψ : Differentiable ℝ ψ) {T : M}
    (h : ∀ᶠ y in 𝓝 x, T.mulVec (ψ y) = r • ψ y) (q : ℝ) (a : Pot) (i : Fin 4) :
    T.mulVec (kineticColumn q a ψ i x) = r • kineticColumn q a ψ i x := by
  have l : Tendsto (fun t : ℝ => x + t • basis i) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • basis i) by fun_prop).tendsto 0
  have d := first_line hψ x i
  have he := (mulVec_line T d).unique
    ((d.const_smul r).congr_of_eventuallyEq (l.eventually h))
  rw [kineticColumn, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, he,
    h.self_of_nhds]
  module

end Zitter.SelfField
