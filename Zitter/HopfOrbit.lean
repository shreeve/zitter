/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfCoordinates

/-!
# The tangent to a Hopf circle

Parametrize by N itself. A component of the homogeneous coordinates
which never vanishes keeps the stereographic denominator positive
for the whole period.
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

private theorem turn_deriv (u : ℂ) (s : ℝ) :
    HasDerivAt (fun r => hopfTurn r * u) (2 * Complex.I * (hopfTurn s * u)) s := by
  have h := ((((hasDerivAt_id' s).ofReal_comp.const_mul 2).mul_const Complex.I).cexp).mul_const u
  unfold hopfTurn
  convert h using 1
  push_cast
  ring

private theorem rotated_sphere {u v : ℂ} (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) (s : ℝ) :
    ‖hopfTurn s * u‖ ^ 2 + ‖hopfTurn s * v‖ ^ 2 = 1 := by
  simpa only [norm_mul, hopfTurn_norm, one_mul] using h

theorem hopf_projection_positive {u v : ℂ} (hu : u ≠ 0) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    0 < 1 + v.re := by
  have hc := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rw [← Complex.normSq_eq_norm_sq v, Complex.normSq_apply] at h
  nlinarith [sq_nonneg v.im, sq_nonneg (v.re + 1)]

private theorem projection_line {u v : ℝ → ℂ} {s : ℝ}
    (du : HasDerivAt u (2 * Complex.I * u s) s) (dv : HasDerivAt v (2 * Complex.I * v s) s)
    (hu : u s ≠ 0) (h : ‖u s‖ ^ 2 + ‖v s‖ ^ 2 = 1) (t : ℝ) :
    HasDerivAt (fun r => hopfPoint t (u r) (v r)) (lossAxis (hopfPoint t (u s) (v s))) s := by
  have a : HasDerivAt (fun r => (u r).re) (-2 * (u s).im) s := by
    have e := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s du
    convert e using 1
    · rfl
    simp [Complex.mul_re, Complex.mul_im]
  have b : HasDerivAt (fun r => (u r).im) (2 * (u s).re) s := by
    have e := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s du
    convert e using 1
    · rfl
    simp [Complex.mul_re, Complex.mul_im]
  have c : HasDerivAt (fun r => (v r).re) (-2 * (v s).im) s := by
    have e := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s dv
    convert e using 1
    · rfl
    simp [Complex.mul_re, Complex.mul_im]
  have d : HasDerivAt (fun r => (v r).im) (2 * (v s).re) s := by
    have e := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s dv
    convert e using 1
    · rfl
    simp [Complex.mul_re, Complex.mul_im]
  have p := hopf_projection_positive hu h
  have k := c.const_add 1
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · convert a.div k p.ne' using 1
    · rfl
    simp [lossAxis, hopfPoint]
    field_simp
    ring
  · convert b.div k p.ne' using 1
    · rfl
    simp [lossAxis, hopfPoint]
    field_simp
    ring
  · convert d.div k p.ne' using 1
    · rfl
    simp [lossAxis, hopfPoint]
    field_simp
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith

/-- Speed along the line is |N|. In particular the orbit stays on
the given slice, returns after π and has nonzero tangent everywhere. -/
theorem hopfOrbit_line (hx : hopfU x ≠ 0) (s : ℝ) :
    HasDerivAt (hopfOrbit x) (lossAxis (hopfOrbit x s)) s :=
  projection_line (turn_deriv _ s) (turn_deriv _ s) (mul_ne_zero (Complex.exp_ne_zero _) hx)
    (rotated_sphere (hopf_coordinates x) s) (x 0)

end Zitter.SelfField
