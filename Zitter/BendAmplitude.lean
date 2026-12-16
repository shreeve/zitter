/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendDirection

/-!
# The amplitude of the tilted column

Translate each transverse Gaussian by the accumulated horizontal
shift. Multiplying by the square root of the stretch accounts
for the amount of material per unit height.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {e L z k t : ℝ} {x : Spacetime} {y : Space}

/-- Spatial log amplitude before normalization. -/
def bendLog (e L : ℝ) (x : Spacetime) :=
  (log (bendStretch e L (x 3)) -
    ((x 1 - bendShift e L (x 3)) ^ 2 + x 2 ^ 2) - bendExponent e L (x 3)) / 2

/-- The gradient has no time component. -/
def bendGradient (e L : ℝ) (x : Spacetime) : Spacetime :=
  let X := bendShift e L (x 3) - x 1
  ![0, X, -x 2, bendZ e L (x 3) X]

theorem bendLog_smooth (he : 0 < e) (L : ℝ) : ContDiff ℝ 1 (bendLog e L) := by
  have c (i : Fin 4) := contDiff_apply (𝕜 := ℝ) (n := 1) (fun _ : Fin 4 => ℝ) i
  have z := ((bendStretch_smooth e L).log (fun u => (bendStretch_pos _ _ u).ne')).comp (c 3)
  have h := (bendShift_smooth e L).comp (c 3)
  have p := (bendExponent_smooth he L).comp (c 3)
  exact ((z.sub ((((c 1).sub h).pow 2).add ((c 2).pow 2))).sub p).div_const _

private theorem bendLog_axis (e L z : ℝ) :
    HasDerivAt (fun y => log (bendStretch e L y))
      (2 * deriv (bendTilt e L) z * bendSlope e L z) z := by
  have c := bendStretch_pos e L z
  convert (bendStretch_derivative e L z).log c.ne' using 1
  field_simp

theorem bendLog_line (he : 0 < e) (hL : e ≤ L) (x : Spacetime) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => bendLog e L (x + s • basis i)) (bendGradient e L x i) 0 := by
  have c := loss_coordinate_line x i
  have z := (bendLog_axis e L (x 3)).comp_of_eq 0 (c 3) (by simp)
  have h := (bendShift_derivative e L (x 3)).comp_of_eq 0 (c 3) (by simp)
  have p := (bendExponent_derivative he hL (x 3)).comp_of_eq 0 (c 3) (by simp)
  have a := ((z.sub ((((c 1).sub h).pow 2).add ((c 2).pow 2))).sub p).div_const 2
  convert a using 1
  · rfl
  fin_cases i <;> simp [basis, Function.comp_def, bendGradient, bendZ] <;> ring

theorem bendLog_square (e L k : ℝ) (x : Spacetime) :
    (k * exp (bendLog e L x)) ^ 2 =
      k ^ 2 * (exp (-((x 1 - bendShift e L (x 3)) ^ 2 + x 2 ^ 2)) *
        (bendStretch e L (x 3) * exp (-bendExponent e L (x 3)))) := by
  have h : bendLog e L x + bendLog e L x =
      -((x 1 - bendShift e L (x 3)) ^ 2 + x 2 ^ 2) +
        (log (bendStretch e L (x 3)) + -bendExponent e L (x 3)) := by
    unfold bendLog
    ring
  rw [mul_pow, sq (exp _), ← exp_add, h, exp_add, exp_add (log _), exp_log (bendStretch_pos _ _ _)]

theorem bendLog_examples :
    bendLog 1 1 0 = 0 ∧ bendLog 1 1 (basis 1) = -(1 / 2) ∧
      bendGradient 1 1 0 1 = 0 ∧ bendGradient 1 1 (basis 1) 1 = -1 := by
  have b := bend_center 1 (show |(0:ℝ)| ≤ 1 by norm_num)
  have p := bendExponent_center 1 (show |(0:ℝ)| ≤ 1 by norm_num)
  norm_num [bendLog, bendGradient, basis, bendShift, b.1, p, bendCore_at_zero]

end Zitter.SelfField
