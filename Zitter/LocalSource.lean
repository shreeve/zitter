/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SourceInverse

/-!
# Locality of the measured Maxwell source identity

Equality of density data on an arbitrarily small spacetime
neighborhood is enough to compare the coefficient equations at
its center. No phase matching or global chart is required.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}
variable {F G : Spacetime → M}

theorem densityJet_congr_at (h : F =ᶠ[𝓝 x] G) : densityJet F x = densityJet G x := by
  funext i
  ext j k : 1
  have t : Tendsto (fun s : ℝ => x + s • basis i) (𝓝 0) (𝓝 x) := by
    have c : Continuous (fun s : ℝ => x + s • basis i) := by fun_prop
    simpa using c.tendsto 0
  have e : (fun s : ℝ => F (x + s • basis i) j k) =ᶠ[𝓝 0]
      fun s : ℝ => G (x + s • basis i) j k := by
    filter_upwards [t.eventually h] with s hs
    rw [hs]
  exact e.deriv_eq

theorem chartPotential_congr_at (h : F =ᶠ[𝓝 x] G) (k : Fin 4) :
    chartPotential F k =ᶠ[𝓝 x] chartPotential G k := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [chartPotential,hy.eq_of_nhds,densityJet_congr_at hy]

theorem fieldCurrent_congr_at (h : a =ᶠ[𝓝 x] b) :
    fieldCurrent a x = fieldCurrent b x := by
  have e (i j) : strength a i j =ᶠ[𝓝 x] strength b i j := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact strength_congr_at hy i j
  have z (i j) : firstD (strength a i j) i x = firstD (strength b i j) i x := by
    rw [firstD,firstD,(e i j).fderiv_eq]
  funext j
  simp only [fieldCurrent,z]

/-- A local version of the source comparison. The alternative
solution may have an unrelated phase, charge and field. -/
theorem local_matrix_source (e : DiracMatrixA m 1 q a ψ) (f : DiracMatrixA n 1 p b φ)
    (s : MaxwellSource q a ψ) (t : MaxwellSource p b φ)
    (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (obs : densityMatrix ∘ ψ =ᶠ[𝓝 x] densityMatrix ∘ φ) (hs : scalarDensity (ψ x) ≠ 0) :
    (p ^ 2 - q ^ 2) • waveCurrent (ψ x) =
      (m - n) • fieldCurrent (massDirection ∘ densityMatrix ∘ ψ) x := by
  obtain ⟨l, hl⟩ := scalar_component_exists hs
  have eq : densityMatrix (ψ x) = densityMatrix (φ x) := obs.eq_of_nhds
  obtain ⟨v,_,nz⟩ := same_matrix_data (ψ := fun _ => ψ x) (φ := fun _ => φ x)
    (funext fun _ => eq) x
  have hl' : φ x l ≠ 0 := (nz l).mp hl
  have du : massDirection ∘ densityMatrix ∘ ψ =ᶠ[𝓝 x] massDirection ∘ densityMatrix ∘ φ :=
    obs.fun_comp massDirection
  have u := density_source_identity e s hψ ha hs hl
  have w := density_source_identity f t hφ hb (v ▸ hs) hl'
  rw [← fieldCurrent_congr_at (chartPotential_congr_at obs l),
    ← fieldCurrent_congr_at du,← eq,u,density_current] at w
  linear_combination (norm := module) -w

end Zitter.SelfField
