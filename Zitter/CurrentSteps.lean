/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfLines

/-!
# Integral curves of the Dirac four-current

The time coordinate itself parametrizes the curve. Positive
density is required at every point of the curve under discussion.
These are curves of the current, without any identification of a
curve with a particle.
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

/-- Divide the entire four-current by its time component.
The value at a node is totalized to zero. -/
def currentRate (v : Col) : Spacetime := (waveCurrent v 0)⁻¹ • waveCurrent v

/-- Coordinate time, positive density and the normalized current as tangent. -/
def CurrentStep (ψ : Spinor) (γ : ℝ → Spacetime) (s : ℝ) : Prop :=
  γ s 0 = s ∧ 0 < waveCurrent (ψ (γ s)) 0 ∧ HasDerivAt γ (currentRate (ψ (γ s))) s

theorem currentRate_time {v : Col} (h : waveCurrent v 0 ≠ 0) :
    currentRate v 0 = 1 := inv_mul_cancel₀ h

theorem currentRate_examples (t : ℝ) :
    currentRate 0 = 0 ∧ currentRate ![1,0,0,0] = basis 0 ∧
      CurrentStep (fun _ => ![1,0,0,0]) (fun s => s • basis 0) t ∧
      ¬CurrentStep 0 (fun s => s • basis 0) t ∧
      ¬CurrentStep (fun _ => ![1,0,0,0]) (fun s => s • basis 0 + s • basis 3) t := by
  have p : waveCurrent ![1,0,0,0] = basis 0 := by
    funext i
    fin_cases i <;> norm_num [waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, basis, Pi.single_apply, Fin.ext_iff]
  have a : currentRate ![1,0,0,0] = basis 0 := by simp [currentRate, p, basis]
  have d : HasDerivAt (fun s : ℝ => s • basis 0) (basis 0) t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const (basis 0)
  refine ⟨by simp [currentRate, waveCurrent], a,
    ⟨by simp [basis], by simp [p, basis], a.symm ▸ d⟩, ?_, ?_⟩
  · intro h
    simpa [waveCurrent] using h.2.1
  intro h
  have e := (d.add ((hasDerivAt_id' t).smul_const (basis 3))).unique h.2.2
  have b := congrFun e 3
  simp [a, basis] at b

theorem currentRate_smooth (hψ : ContDiff ℝ 1 ψ) (hx : waveCurrent (ψ x) 0 ≠ 0) :
    ContDiffAt ℝ 1 (fun y => currentRate (ψ y)) x := by
  have h : ContDiff ℝ 1 (fun y => waveCurrent (ψ y)) :=
    contDiff_pi.mpr fun i => (smooth_current i).comp hψ
  exact (((smooth_current 0).comp hψ).contDiffAt.inv hx).smul h.contDiffAt

theorem currentStep_local_unique (hψ : ContDiff ℝ 1 ψ)
    (a : ∀ᶠ r in 𝓝 s, CurrentStep ψ γ r) (b : ∀ᶠ r in 𝓝 s, CurrentStep ψ σ r)
    (e : γ s = σ s) : γ =ᶠ[𝓝 s] σ := by
  obtain ⟨K,U,hU,hL⟩ := (currentRate_smooth hψ a.self_of_nhds.2.1.ne').exists_lipschitzOnWith
  have u := a.self_of_nhds.2.2.continuousAt.eventually (eventually_mem_set.mpr hU)
  rw [e] at hU
  have v := b.self_of_nhds.2.2.continuousAt.eventually (eventually_mem_set.mpr hU)
  exact ODE_solution_unique_of_eventually (v := fun _ y => currentRate (ψ y))
    (s := fun _ => U) (K := K) (Eventually.of_forall fun _ => hL)
    ((a.mono fun _ h => h.2.2).and u) ((b.mono fun _ h => h.2.2).and v) e

theorem currentStep_unique (hψ : ContDiff ℝ 1 ψ)
    (a : ∀ r, CurrentStep ψ γ r) (b : ∀ r, CurrentStep ψ σ r)
    (e : γ s = σ s) : γ = σ := by
  have p : Continuous γ := continuous_iff_continuousAt.mpr fun r => (a r).2.2.continuousAt
  have q : Continuous σ := continuous_iff_continuousAt.mpr fun r => (b r).2.2.continuousAt
  have h : IsClopen {r | γ r = σ r} :=
    ⟨isClosed_eq p q, isOpen_iff_mem_nhds.mpr fun _ h =>
      currentStep_local_unique hψ (Eventually.of_forall a) (Eventually.of_forall b) h⟩
  exact funext fun t => show t ∈ {r | γ r = σ r} by rw [h.eq_univ ⟨s,e⟩]; exact mem_univ _

end Zitter.SelfField
