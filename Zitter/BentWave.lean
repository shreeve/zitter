/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BendAmplitude

/-!
# Exact tilted static solutions of the Dirac equation

At m = 1/2 and q = 1, a prescribed real potential confines a wave
whose spatial current is zero and whose spin direction varies with
height. No Maxwell equation or postulate about a moving point is used.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {e L z k t : ℝ} {x : Spacetime} {y : Space}

/-- A bent Gaussian with arbitrary real normalization k. -/
def bentWave (e L k : ℝ) (x : Spacetime) : Col :=
  (k * exp (bendLog e L x)) • bendUnit (bendAngle e (x 3)) (bendTilt e L (x 3))

/-- The accompanying real scalar and vector potential. -/
def bentPotential (e L : ℝ) (x : Spacetime) : Spacetime :=
  let t := bendAngle e (x 3)
  let h := bendTilt e L (x 3)
  let p := bendGradient e L x
  bendField (1 / 2) (cos t) (sin t) (cos h) (sin h) (p 1) (p 2) (p 3)
    (deriv (bendAngle e) (x 3)) (deriv (bendTilt e L) (x 3))

theorem bentWave_smooth (he : 0 < e) (L k : ℝ) : ContDiff ℝ 1 (bentWave e L k) := by
  have a := bendUnit_smooth (bendAngle_smooth he) (bendTilt_smooth e L)
  exact (contDiff_const.mul (bendLog_smooth he L).exp).smul (a.comp (contDiff_apply ℝ _ 3))

theorem bentWave_steady (e L k : ℝ) (x : Spacetime) (r : ℝ) :
    bentWave e L k (x + r • basis 0) = bentWave e L k x := by
  simp [bentWave, bendLog, basis]

private def waveDerivative (e L : ℝ) (x : Spacetime) :=
  let t := bendAngle e (x 3)
  let h := bendTilt e L (x 3)
  let p := bendGradient e L x
  bendDerivative (cos t) (sin t) (cos h) (sin h) (p 1) (p 2) (p 3)
    (deriv (bendAngle e) (x 3)) (deriv (bendTilt e L) (x 3))

private theorem bentWave_line (he : 0 < e) (hL : e ≤ L) (k : ℝ)
    (x : Spacetime) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => bentWave e L k (x + s • basis i))
      ((k * exp (bendLog e L x)) • waveDerivative e L x i) 0 := by
  have g := (bendLog_line he hL x i).exp.const_mul k
  have t := ((bendAngle_smooth he).differentiable one_ne_zero (x 3)).hasDerivAt
  have h := ((bendTilt_smooth e L).differentiable one_ne_zero (x 3)).hasDerivAt
  have a := (bendUnit_line t h).scomp_of_eq 0 (loss_coordinate_line x i 3) (by simp)
  convert g.smul a using 1
  · rfl
  have p : ![0, bendGradient e L x 1, bendGradient e L x 2, bendGradient e L x 3] =
      bendGradient e L x := by funext j; fin_cases j <;> rfl
  simp only [Function.comp_def, zero_smul, add_zero, waveDerivative, bendDerivative,
    p, bendUnit, smul_add, mul_smul]
  module

private theorem bent_action (he : 0 < e) (hL : e ≤ L) (x : Spacetime) :
    ∑ i, (currentMatrix i).mulVec (Complex.I • waveDerivative e L x i) =
      columnSource (1 / 2) (bentPotential e L x)
        (bendUnit (bendAngle e (x 3)) (bendTilt e L (x 3))) :=
  bend_action (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _)
    (bendZ_projection e L (x 3) (bendGradient e L x 1)) (bend_timing he hL (x 3))

/-- Exact at every height, including both joins and the center. -/
theorem bent_dirac (he : 0 < e) (hL : e ≤ L) (k : ℝ) :
    DiracMatrixA (1 / 2) 1 1 (bentPotential e L) (bentWave e L k) := by
  rw [dirac_column_iff]
  intro x
  refine ⟨_, bentWave_line he hL k x, ?_⟩
  rw [one_smul]
  simp only [smul_comm Complex.I (k * exp (bendLog e L x)), Matrix.mulVec_smul,
    ← Finset.smul_sum]
  have h := bent_action he hL x
  simp only [Matrix.mulVec_smul, ← Finset.smul_sum] at h
  rw [h, bentWave, columnSource_expand, columnSource_expand]
  simp only [smul_add, Finset.smul_sum, Matrix.mulVec_smul, smul_comm (k * exp (bendLog e L x))]

theorem bent_rest (e L k : ℝ) (x : Spacetime) (i : Fin 3) :
    waveCurrent (bentWave e L k x) i.succ = 0 := bend_rest _ _ _ i

theorem bent_nonzero (e L : ℝ) (hk : k ≠ 0) (x : Spacetime) :
    0 < waveCurrent (bentWave e L k x) 0 := by
  rw [bentWave, bend_density]
  exact sq_pos_of_ne_zero (mul_ne_zero hk (exp_pos _).ne')

theorem bentWave_examples :
    bentWave 1 1 0 0 = 0 ∧ bentWave 1 1 1 0 ≠ 0 ∧
      bentPotential 1 1 0 2 = 0 ∧ bentPotential 1 1 (basis 1) 2 = 1 := by
  have p := (bend_center 1 (show |(0:ℝ)| ≤ 1 by norm_num)).2.2
  have a : bendTilt 1 1 =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds (show -(1:ℝ) < 0 by norm_num) one_pos] with z hz
    exact (bend_center 1 (abs_lt.mpr hz).le).2.2
  norm_num [a.deriv_eq, bentWave, bentPotential, bendGradient, bendField, basis, bendShift, p,
    bendLog_examples.1, bendSign_examples.1, bendUnit, bendColumn]

end Zitter.SelfField
