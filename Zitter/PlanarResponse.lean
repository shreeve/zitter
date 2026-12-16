/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarJet

/-!
# Field and Maxwell response of the normalized current

Near the center, σ is nonzero, so the field and its divergence
can be evaluated using ordinary derivatives of the one-dimensional
profile. We never require σ to be nonzero far from the center.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev State := Fin 6 → ℝ
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {m q w : ℝ} {u : ℝ → State} {x : Spacetime}

private theorem planar_first {F : ℝ → Spacetime} (h : ContDiffAt ℝ 2 F (x 1)) (i : Fin 4) :
    firstD (fun y => F (y 1)) i x = basis i 1 • deriv F (x 1) := by
  have d := h.differentiableAt (by decide)
  have t : DifferentiableAt ℝ (fun y : Spacetime => F (y 1)) x :=
    d.comp x (differentiableAt_apply 1 x)
  exact (hasDerivAt_partial t i).unique (planar_line d.hasDerivAt i)

private theorem field_planar {F : ℝ → Spacetime} (h : ContDiffAt ℝ 2 F 0)
    (p : HasDerivAt F ![0, 0, 1, 0] 0) (r : HasDerivAt (deriv F) ![1, 0, 1, 0] 0) :
    let A : Pot := fun y => F (y 1)
    strength A 1 2 0 = -1 ∧ fieldCurrent A 0 = ![-1,0,-1,0] := by
  intro A
  have a : ContDiffAt ℝ 2 A 0 :=
    h.comp (0 : Spacetime) (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffAt
  have v : ∀ᶠ y in 𝓝 (0 : Spacetime), ContDiffAt ℝ 2 F (y 1) :=
    (continuous_apply (1 : Fin 4)).continuousAt.eventually (h.eventually (by decide))
  have e (i j : Fin 4) : strength A i j =ᶠ[𝓝 (0 : Spacetime)]
      fun y => η j * (basis i 1 * deriv F (y 1) j) - η i * (basis j 1 * deriv F (y 1) i) := by
    filter_upwards [v] with y hy
    unfold A
    rw [strength,planar_first hy i,planar_first hy j]
    rfl
  have de (i j : Fin 4) :
      firstD (strength A i j) i 0 =
        η j * (basis i 1 * (basis i 1 * ![1, 0, 1, 0] j)) -
        η i * (basis j 1 * (basis i 1 * ![1, 0, 1, 0] i)) := by
    have d := hasDerivAt_pi.mp (planar_line (x := 0) r i)
    have k := (e i j).comp_tendsto
      (show Tendsto (fun s : ℝ => (0 : Spacetime) + s • basis i) (𝓝 0) (𝓝 0) by
        have ct : Continuous (fun s : ℝ => (0 : Spacetime) + s • basis i) := by fun_prop
        have ht : Tendsto (fun s : ℝ => (0 : Spacetime) + s • basis i)
            (𝓝 0) (𝓝 ((0 : Spacetime) + (0 : ℝ) • basis i)) := ct.tendsto 0
        rw [zero_smul,add_zero] at ht
        exact ht)
    exact (hasDerivAt_partial ((smooth_strength_at a i j).differentiableAt one_ne_zero) i).unique
      (k.hasDerivAt_iff.mpr ((((d j).const_mul (basis i 1)).const_mul (η j)).sub
        (((d i).const_mul (basis j 1)).const_mul (η i))))
  constructor
  · simp only [(e 1 2).self_of_nhds,Pi.zero_apply,p.deriv]
    norm_num [basis,η]
  · funext j
    simp only [fieldCurrent, de, Fin.sum_univ_four]
    fin_cases j <;> norm_num [basis,η]

/-- The current has zero spatial part at the center. The same
is false for the Maxwell response of j/σ. -/
theorem planar_response (e : u 0 = planarSeed m w) (hu : ContDiff ℝ 2 u)
    (d : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    let ψ : Spinor := fun y => planarColumn (u (y 1))
    let U := massDirection ∘ densityMatrix ∘ ψ
    scalarDensity (ψ 0) = 1 ∧ ψ 0 0 = 1 ∧ waveCurrent (ψ 0) = ![1,0,0,0] ∧
    strength U 1 2 0 = -1 ∧ fieldCurrent U 0 = ![-1,0,-1,0] := by
  intro ψ U
  have a : scalarDensity (ψ 0) = 1 := by simp [ψ, planar_scalar, e, planarSeed]
  have b : ψ 0 0 = 1 := by norm_num [ψ, planarColumn, e, planarSeed]
  have c : waveCurrent (ψ 0) = ![1,0,0,0] := by norm_num [ψ, planar_current, e, planarSeed]
  have g := massDirection_smooth (ψ := ψ) (planar_regular hu q).1 (a.trans_ne one_ne_zero)
  have f : ContDiffAt ℝ 2 (massDirection ∘ densityMatrix ∘ planarColumn ∘ u) 0 := by
    have h : ContDiffAt ℝ 2 U ((0 : ℝ) • basis 1) := by rw [zero_smul]; exact g
    have j : ContDiffAt ℝ 2 (fun s : ℝ => s • basis 1) 0 := by fun_prop
    have v := h.comp (0 : ℝ) j
    simpa [U,ψ,Function.comp_def,basis] using! v
  obtain ⟨p,r⟩ := planar_direction_jet e d
  exact ⟨a,b,c,field_planar f p r⟩

end Zitter.SelfField
