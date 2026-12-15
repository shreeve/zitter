/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ClockReadout

/-!
# A phase derivative on a local patch

Take the imaginary part of the logarithmic derivative of a
nonzero complex component. No choice of angle, logarithm or
global gauge function is required.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {z : Spacetime → ℂ} {x : Spacetime}

/-- Raised derivative of the phase on the set z ≠ 0. -/
def phaseGradient (z : Spacetime → ℂ) (y : Spacetime) : Spacetime :=
  fun i => η i * (firstD z i y / z y).im

theorem phaseGradient_diff (hz : ContDiff ℝ 2 z) (nz : z x ≠ 0) :
    DifferentiableAt ℝ (phaseGradient z) x := by
  apply differentiableAt_pi.mpr
  intro l
  have g : ContDiff ℝ 1 (firstD z l) :=
    (hz.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have h : ContDiffAt ℝ 1 (fun y => firstD z l y / z y) x := by
    simp only [div_eq_mul_inv]
    exact g.contDiffAt.mul ((hz.contDiffAt.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).inv nz)
  exact (Complex.imCLM.differentiableAt.comp x
    (h.differentiableAt one_ne_zero)).const_mul _

private theorem phase_slope (hz : ContDiff ℝ 2 z) (nz : z x ≠ 0) (i j : Fin 4) :
    firstD (phaseGradient z) i x j =
      η j * ((secondD z i j x * z x - firstD z j x * firstD z i x) / z x ^ 2).im := by
  have h := hz.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have b := phaseGradient_diff hz nz
  have l := (second_line hz x i j).fun_div (first_line h x i)
    (show z (x + (0 : ℝ) • basis i) ≠ 0 by simpa)
  have e := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 l).const_mul (η j)
  simp only [zero_smul, add_zero] at e
  exact (hasDerivAt_pi.mp (hasDerivAt_partial b i) j).unique e

theorem phaseGradient_closed (hz : ContDiff ℝ 2 z) (nz : z x ≠ 0) (i j : Fin 4) :
    strength (phaseGradient z) i j x = 0 := by
  rw [strength, phase_slope hz nz, phase_slope hz nz, ← mul_assoc (η j), η_mul_self,
    ← mul_assoc (η i), η_mul_self, second_swap hz x i j, mul_comm (firstD z j x), sub_self]

theorem phaseGradient_examples (i : Fin 4) :
    phaseGradient (fun _ => 1) 0 = 0 ∧
    phaseGradient (fun y => 1 + Complex.I * (y i : ℂ)) 0 i = η i := by
  constructor
  · funext k
    simp [phaseGradient, firstD]
  · let f : Spacetime → ℂ := fun y => 1 + Complex.I * (y i : ℂ)
    have h : Differentiable ℝ f := by unfold f; fun_prop
    have d : HasDerivAt (fun t : ℝ => ((0 : Spacetime) + t • basis i) i) 1 0 := by
      simpa [basis] using hasDerivAt_id' (0 : ℝ)
    have k := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 d).const_mul
      Complex.I).const_add 1
    have e := (first_line h 0 i).unique k
    change η i * (firstD f i 0 / f 0).im = η i
    rw [e]
    simp [f]

end Zitter.SelfField
