/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PolarLine
import Zitter.LossDerivative
import Zitter.DiracInverse

/-!
# A family of exact, fully spin-aligned Dirac waves

A Gaussian in the transverse plane solves a Pauli zero-mode
equation in a uniform magnetic field. A longitudinal electric
potential confines a two-component profile. The solution is
static in the displayed gauge, with unit charge coupling.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {b m k t : ℝ} {x : Spacetime} {y : Space}

private def transverse (x : Spacetime) := exp (-(x 1 ^ 2 + x 2 ^ 2) / 2)

/-- Static magnetic vector potential with a prescribed scalar well. -/
def channelPotential (m b : ℝ) (x : Spacetime) : Spacetime :=
  ![polarVoltage m b (x 3), -x 2, x 1, 0]

private def aligned (f g : ℝ) : Col := ![(f : ℂ), 0, Complex.I * (g : ℂ), 0]

/-- The amplitude k includes any normalization. The smoothing
parameter b is strictly positive in the solution theorem. -/
def channelWave (m b k : ℝ) (x : Spacetime) : Col :=
  (k * transverse x) • aligned (polarUpper m b (x 3)) (polarLower m b (x 3))

theorem channel_steady (m b k : ℝ) (x : Spacetime) (s : ℝ) :
    channelWave m b k (x + s • basis 0) = channelWave m b k x := by
  simp [channelWave, transverse, basis]

theorem channel_smooth (m : ℝ) (hb : 0 < b) (k : ℝ) :
    ContDiff ℝ 2 (channelWave m b k) ∧ ContDiff ℝ 2 (channelPotential m b) := by
  obtain ⟨f, g, h⟩ := polar_line_smooth m hb
  have i := contDiff_apply (𝕜 := ℝ) (n := 2) (fun _ : Fin 4 => ℝ) 3
  have u : ContDiff ℝ 2 transverse := by unfold transverse; fun_prop
  constructor
  · apply (contDiff_const.mul u).smul
    rw [contDiff_pi]
    intro j
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp (f.comp i)
    · exact contDiff_const
    · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (g.comp i))
    exact contDiff_const
  rw [contDiff_pi]
  intro j
  fin_cases j
  · exact h.comp i
  · exact (contDiff_apply ℝ _ 2).neg
  · exact contDiff_apply ℝ _ 1
  exact contDiff_const

private def channelD (m V X Y f g : ℝ) (i : Fin 4) : Col :=
  (-(X * basis i 1 + Y * basis i 2)) • aligned f g +
    basis i 3 • aligned ((m - V) * g) ((m + V) * f)

private theorem aligned_line (m : ℝ) (hb : 0 < b) (z : ℝ) :
    HasDerivAt (fun s => aligned (polarUpper m b s) (polarLower m b s))
      (aligned ((m - polarVoltage m b z) * polarLower m b z)
        ((m + polarVoltage m b z) * polarUpper m b z)) z := by
  obtain ⟨f,g⟩ := polar_line_deriv m hb z
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact f.ofReal_comp
  · exact hasDerivAt_const _ _
  · exact g.ofReal_comp.const_mul Complex.I
  exact hasDerivAt_const _ _

private theorem channel_line (m : ℝ) (hb : 0 < b) (k : ℝ) (x : Spacetime) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => channelWave m b k (x + s • basis i))
      ((k * transverse x) • channelD m (polarVoltage m b (x 3)) (x 1) (x 2)
        (polarUpper m b (x 3)) (polarLower m b (x 3)) i) 0 := by
  have l := loss_coordinate_line x i
  have r : HasDerivAt (fun s : ℝ => k * transverse (x + s • basis i))
      (k * transverse x * -(x 1 * basis i 1 + x 2 * basis i 2)) 0 := by
    convert (((((l 1).pow 2).add ((l 2).pow 2)).neg.div_const 2).exp.const_mul k) using 1
    · rfl
    simp only [Pi.pow_apply, Pi.add_apply, Pi.neg_apply, zero_smul, Pi.zero_apply, add_zero,
      transverse]
    ring
  have h := (aligned_line m hb (x 3)).scomp_of_eq 0 (l 3) (by simp)
  convert r.smul h using 1
  · rfl
  simp only [Function.comp_def, zero_smul, add_zero, channelD, smul_add, mul_smul]
  module

set_option maxHeartbeats 900000 in
-- Compare the four column entries after taking out the common transverse factor.
private theorem channel_action (m V X Y f g : ℝ) :
    ∑ i, (currentMatrix i).mulVec (Complex.I • channelD m V X Y f g i) =
      columnSource m ![V, -Y, X, 0] (aligned f g) := by
  rw [columnSource_expand]
  change _ = m • CorrelationCircle.B.mulVec (aligned f g) +
    ∑ i, (η i * ![V, -Y, X, 0] i) • (currentMatrix i).mulVec (aligned f g)
  funext i
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
  fin_cases i <;> apply Complex.ext <;>
    simp [current_entries, A, CorrelationCircle.B, standardCoeffs, η, aligned,
      channelD, basis, Complex.real_smul, Complex.mul_im, Complex.mul_re] <;> ring

/-- Exact solution in the displayed external field, at every real
mass and every positive rounding length. -/
theorem channel_dirac (m : ℝ) (hb : 0 < b) (k : ℝ) :
    DiracMatrixA m 1 1 (channelPotential m b) (channelWave m b k) := by
  rw [dirac_column_iff]
  intro x
  refine ⟨_, channel_line m hb k x, ?_⟩
  rw [one_smul]
  simp only [smul_comm Complex.I (k * transverse x), Matrix.mulVec_smul,
    ← Finset.smul_sum]
  have h := channel_action m (polarVoltage m b (x 3)) (x 1) (x 2)
    (polarUpper m b (x 3)) (polarLower m b (x 3))
  simp only [Matrix.mulVec_smul, ← Finset.smul_sum] at h
  rw [h, channelWave, columnSource_expand, columnSource_expand, channelPotential]
  simp only [smul_add, Finset.smul_sum, Matrix.mulVec_smul, smul_comm (k * transverse x)]

/-- Positive throughout space for a nonzero normalization. -/
theorem channel_density (m b k : ℝ) (x : Spacetime) :
    waveCurrent (channelWave m b k x) 0 =
      k^2 * (exp (-(x 1^2 + x 2^2)) * exp (-2*m * √(b^2 + x 3^2))) := by
  have h (f g : ℝ) : waveCurrent (aligned f g) 0 = f^2 + g^2 := by
    simp [waveCurrent, aligned, dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
    ring
  have e : transverse x ^ 2 = exp (-(x 1^2 + x 2^2)) := by
    rw [transverse, sq, ← exp_add]
    congr 1
    ring
  rw [channelWave, current_smul, Pi.smul_apply, smul_eq_mul, h, polar_line_density, mul_pow, e]
  ring

theorem channel_examples (m b : ℝ) :
    channelWave m b 0 0 = 0 ∧ 0 < waveCurrent (channelWave m b 1 0) 0 ∧
    channelPotential m b 0 2 = 0 ∧ channelPotential m b (basis 1) 2 = 1 := by
  refine ⟨by simp [channelWave], ?_, by simp [channelPotential], by simp [channelPotential, basis]⟩
  rw [channel_density]
  positivity

/-- The spatial axial current will be exactly polarized along z.
Both down slots vanish. -/
theorem channel_aligned (m b k : ℝ) (x : Spacetime) :
    channelWave m b k x 1 = 0 ∧ channelWave m b k x 3 = 0 := by
  simp [channelWave, aligned]

theorem channel_overlap (m : ℝ) (hb : 0 < b) (k : ℝ) (x : Spacetime) :
    let u := channelWave m b k x
    2 * (star (u 0) * u 2 + star (u 1) * u 3).im =
      -x 3 / √(b^2 + x 3^2) * waveCurrent u 0 := by
  intro u
  have h (c f g : ℝ) :
      2 * (star ((c • aligned f g) 0) * (c • aligned f g) 2 +
        star ((c • aligned f g) 1) * (c • aligned f g) 3).im = c^2 * (2*f*g) := by
    simp [aligned, Complex.mul_im]
    ring
  have e : transverse x ^ 2 = exp (-(x 1^2 + x 2^2)) := by
    rw [transverse, sq, ← exp_add]
    congr 1
    ring
  unfold u
  rw [channel_density, channelWave, h, polar_line_overlap m hb, mul_pow, e]
  ring

theorem channel_rest (m b k : ℝ) (x : Spacetime) (i : Fin 3) :
    waveCurrent (channelWave m b k x) i.succ = 0 := by
  rw [channelWave, current_smul, Pi.smul_apply, smul_eq_mul]
  apply mul_eq_zero_of_right
  fin_cases i <;>
    simp [aligned, waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]

end Zitter.SelfField
