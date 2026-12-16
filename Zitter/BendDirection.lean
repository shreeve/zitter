/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendData
import Zitter.BendExponent

/-!
# Coordinate derivatives of the tilted unit column

The shape of the column depends on height through the chiral and
spin angles. Neither curve needs a nonsingular coordinate chart
on projective space.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {e L z k t : ℝ} {x : Spacetime} {y : Space}

theorem bendUnit_smooth {θ h : ℝ → ℝ} (ct : ContDiff ℝ 1 θ) (ch : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (fun z => bendUnit (θ z) (h z)) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact Complex.ofRealCLM.contDiff.comp (ct.cos.mul ch.cos)
  · exact Complex.ofRealCLM.contDiff.comp (ct.cos.mul ch.sin)
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (ct.sin.mul ch.cos))
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (ct.sin.mul ch.sin))

theorem bendUnit_examples :
    bendUnit 0 0 = ![1,0,0,0] ∧ bendUnit 0 (π / 2) ≠ bendUnit 0 0 ∧
      bendUnit (π / 2) 0 ≠ bendUnit 0 0 := by
  refine ⟨bendColumn_examples.1, fun h => ?_, fun h => ?_⟩ <;>
    have m := congrFun h 0 <;> norm_num [bendUnit, bendColumn] at m

theorem bendUnit_line {θ h : ℝ → ℝ} {u v : ℝ}
    (ct : HasDerivAt θ u z) (ch : HasDerivAt h v z) :
    HasDerivAt (fun y => bendUnit (θ y) (h y))
      (u • bendColumn (-sin (θ z)) (cos (θ z)) (cos (h z)) (sin (h z)) +
       v • bendColumn (cos (θ z)) (sin (θ z)) (-sin (h z)) (cos (h z))) z := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (ct.cos.mul ch.cos).ofReal_comp using 1
    · rfl
    simp [bendColumn, Complex.real_smul]
    ring
  · convert (ct.cos.mul ch.sin).ofReal_comp using 1
    · rfl
    simp [bendColumn, Complex.real_smul]
    ring
  · convert (ct.sin.mul ch.cos).ofReal_comp.const_mul Complex.I using 1
    · rfl
    simp [bendColumn, Complex.real_smul]
    ring
  convert (ct.sin.mul ch.sin).ofReal_comp.const_mul Complex.I using 1
  · rfl
  simp [bendColumn, Complex.real_smul]
  ring

/-- The derivative of the log amplitude along the selected axis. -/
def bendZ (e L z X : ℝ) : ℝ :=
  bendSlope e L z * (deriv (bendTilt e L) z - X) -
    bendStretch e L z * bendSign e z / 2

theorem bendZ_examples :
    bendZ 1 1 0 1 = 0 ∧ bendZ 1 1 1 0 = -(1 / 2) := by
  obtain ⟨a,b,_⟩ := bend_center 1 (show |(0:ℝ)| ≤ 1 by norm_num)
  obtain ⟨d,f,_⟩ := bend_center 1 (show |(1:ℝ)| ≤ 1 by norm_num)
  norm_num [bendZ, a, b, d, f, bendSign_examples.2.1, bendSign_examples.2.2.1]

/-- The longitudinal derivative, spin rotation and transverse
motion combine to give exactly the mass term. -/
theorem bendZ_projection (e L z X : ℝ) :
    let h := bendTilt e L z
    let θ := bendAngle e z
    2 * cos h * sin h * (X - deriv (bendTilt e L) z) +
      (cos h ^ 2 - sin h ^ 2) * bendZ e L z X = 1 / 2 * (2 * cos θ * sin θ) := by
  intro h θ
  unfold h θ
  rw [mul_right_comm 2 (cos _) (sin _), ← sin_two_mul, ← cos_two_mul',
    bendTilt_cos, bendTilt_sin, bendZ, bendSign, sin_two_mul]
  have := bendStretch_pos e L z
  field_simp
  ring

end Zitter.SelfField
