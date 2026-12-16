/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PolarChannel
import Zitter.ChannelData

/-!
# Spin perpendicular to the measured axis

The channel of Campos et al. also gives the zero projection
endpoint. Put its spin along x, fix m = 1/2 and vary the uniform
magnetic field to shrink both transverse coordinates.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {b m k t : ℝ} {x : Spacetime} {y : Space}

private def sidePair (f g : ℝ) : Col :=
  ![↑f, ↑f, Complex.I * ↑g, Complex.I * ↑g]

private def sideScale (b k : ℝ) (x : Spacetime) :=
  k * exp (-b * (x 2 ^ 2 + x 3 ^ 2) / 2)

/-- The spinor points along x. The common real scale k absorbs
the factor of two in the squared norm of the Pauli pair. -/
def sideWave (b k : ℝ) (x : Spacetime) : Col :=
  sideScale b k x • sidePair (polarUpper (1 / 2) 1 (x 1)) (polarLower (1 / 2) 1 (x 1))

/-- Static potential for the transversely aligned solution. -/
def sidePotential (b : ℝ) (x : Spacetime) : Spacetime :=
  ![polarVoltage (1 / 2) 1 (x 1), 0, -b * x 3, b * x 2]

theorem sideWave_smooth (b k : ℝ) :
    ContDiff ℝ 1 (sideWave b k) ∧ Continuous (sidePotential b) := by
  obtain ⟨f,g,h⟩ := polar_line_smooth (1 / 2) one_pos
  have c (i : Fin 4) := contDiff_apply (𝕜 := ℝ) (n := 1) (fun _ : Fin 4 => ℝ) i
  have a := Complex.ofRealCLM.contDiff.comp ((f.of_le (show 1 ≤ 2 by decide)).comp (c 1))
  have d := Complex.ofRealCLM.contDiff.comp ((g.of_le (show 1 ≤ 2 by decide)).comp (c 1))
  constructor
  · have p : ContDiff ℝ 1 (sideScale b k) := by unfold sideScale; fun_prop
    apply p.smul
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact a
    · exact a
    · exact contDiff_const.mul d
    exact contDiff_const.mul d
  apply continuous_pi
  intro i
  fin_cases i
  · exact h.continuous.comp (c 1).continuous
  · exact continuous_const
  · exact continuous_const.mul (c 3).continuous
  exact continuous_const.mul (c 2).continuous

theorem sideWave_steady (b k : ℝ) (x : Spacetime) (r : ℝ) :
    sideWave b k (x + r • basis 0) = sideWave b k x := by
  simp [sideWave, sideScale, basis]

private def sideD (V Y Z f g : ℝ) (i : Fin 4) : Col :=
  (-(Y * basis i 2 + Z * basis i 3)) • sidePair f g +
    basis i 1 • sidePair ((1 / 2 - V) * g) ((1 / 2 + V) * f)

private theorem side_line (b k : ℝ) (x : Spacetime) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => sideWave b k (x + s • basis i))
      (sideScale b k x • sideD (polarVoltage (1 / 2) 1 (x 1)) (b * x 2) (b * x 3)
        (polarUpper (1 / 2) 1 (x 1)) (polarLower (1 / 2) 1 (x 1)) i) 0 := by
  have line (z) : HasDerivAt (fun s => sidePair (polarUpper (1 / 2) 1 s) (polarLower (1 / 2) 1 s))
      (sidePair ((1 / 2 - polarVoltage (1 / 2) 1 z) * polarLower (1 / 2) 1 z)
        ((1 / 2 + polarVoltage (1 / 2) 1 z) * polarUpper (1 / 2) 1 z)) z := by
    obtain ⟨f,g⟩ := polar_line_deriv (1 / 2) one_pos z
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact f.ofReal_comp
    · exact f.ofReal_comp
    · exact g.ofReal_comp.const_mul Complex.I
    exact g.ofReal_comp.const_mul Complex.I
  have c := loss_coordinate_line x i
  have u : HasDerivAt (fun r : ℝ => sideScale b k (x + r • basis i))
      (sideScale b k x * -(b * x 2 * basis i 2 + b * x 3 * basis i 3)) 0 := by
    convert ((((((c 2).pow 2).add ((c 3).pow 2)).const_mul (-b)).div_const 2).exp.const_mul k)
      using 1
    · rfl
    simp only [Pi.pow_apply, Pi.add_apply, zero_smul, Pi.zero_apply, add_zero, sideScale]
    ring
  have h := (line (x 1)).scomp_of_eq 0 (c 1) (by simp)
  convert u.smul h using 1
  · rfl
  simp only [Function.comp_def, zero_smul, add_zero, sideD, smul_add, mul_smul]
  module

set_option maxHeartbeats 1150000 in
-- Expand the four matrix rows after factoring out the Gaussian.
private theorem side_action (V Y Z f g : ℝ) :
    ∑ i, (currentMatrix i).mulVec (Complex.I • sideD V Y Z f g i) =
      columnSource (1 / 2) ![V, 0, -Z, Y] (sidePair f g) := by
  rw [columnSource_expand]
  change _ = (1 / 2:ℝ) • CorrelationCircle.B.mulVec (sidePair f g) +
    ∑ i, (η i * ![V, 0, -Z, Y] i) • (currentMatrix i).mulVec (sidePair f g)
  funext i
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
  fin_cases i <;> apply Complex.ext <;>
    simp [current_entries, A, CorrelationCircle.B, standardCoeffs, η, sidePair,
      sideD, basis, Complex.real_smul, Complex.mul_im, Complex.mul_re] <;> ring

theorem side_dirac (b k : ℝ) : DiracMatrixA (1 / 2) 1 1 (sidePotential b) (sideWave b k) := by
  rw [dirac_column_iff]
  intro x
  refine ⟨_, side_line b k x, ?_⟩
  rw [one_smul]
  simp only [smul_comm Complex.I (sideScale b k x), Matrix.mulVec_smul, ← Finset.smul_sum]
  have h := side_action (polarVoltage (1 / 2) 1 (x 1)) (b * x 2) (b * x 3)
    (polarUpper (1 / 2) 1 (x 1)) (polarLower (1 / 2) 1 (x 1))
  simp only [Matrix.mulVec_smul, ← Finset.smul_sum] at h
  rw [h, sideWave, columnSource_expand, columnSource_expand, sidePotential, neg_mul]
  simp only [smul_add, Finset.smul_sum, Matrix.mulVec_smul, smul_comm (sideScale b k x)]

theorem side_density (b k : ℝ) (x : Spacetime) :
    waveCurrent (sideWave b k x) 0 = (2 * k ^ 2) *
      (exp (-√(1 + x 1 ^ 2)) * exp (-b * x 2 ^ 2) * exp (-b * x 3 ^ 2)) := by
  have p (f g : ℝ) : waveCurrent (sidePair f g) 0 = 2 * (f ^ 2 + g ^ 2) := by
    simp [waveCurrent, sidePair, dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
    ring
  have u : sideScale b k x ^ 2 =
      k ^ 2 * (exp (-b * x 2 ^ 2) * exp (-b * x 3 ^ 2)) := by
    rw [sideScale, mul_pow, sq (exp _), ← exp_add, ← exp_add]
    congr 2
    ring
  rw [sideWave, current_smul, Pi.smul_apply, smul_eq_mul, p, polar_line_density, u]
  norm_num
  ring

theorem side_rest (b k : ℝ) (x : Spacetime) (i : Fin 3) :
    waveCurrent (sideWave b k x) i.succ = 0 := by
  rw [sideWave, current_smul, Pi.smul_apply, smul_eq_mul]
  apply mul_eq_zero_of_right
  fin_cases i <;>
    simp [sidePair, waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]

theorem side_spin (b k : ℝ) (x : Spacetime) : axialCurrent (sideWave b k x) 3 = 0 := by
  simp [axial_z, spinProjection, sigmaZ, sideWave, sidePair, dotProduct,
    Fin.sum_univ_four, Complex.real_smul]

theorem side_external (hb : 0 < b) (hk : k ≠ 0) :
    ¬ MaxwellSource 1 (sidePotential b) (sideWave b k) := by
  intro src
  have p := translated_scalar_source src one_ne_zero (v := basis 2)
    (fun z => by simp [sidePotential, basis]) 0
  rw [zero_add, side_density, side_density] at p
  norm_num [basis, hk, hb.ne'] at p

theorem side_examples :
    sideWave 1 0 0 = 0 ∧ sideWave 1 1 0 ≠ 0 ∧
      sidePotential 1 0 3 = 0 ∧ sidePotential 1 (basis 2) 3 = 1 := by
  refine ⟨by simp [sideWave, sideScale], fun h => ?_, by simp [sidePotential],
    by simp [sidePotential, basis]⟩
  have p := side_density 1 1 0
  rw [h] at p
  have a : waveCurrent 0 0 = 0 := by simp [waveCurrent]
  rw [a] at p
  exact (ne_of_gt (by positivity)).symm p

end Zitter.SelfField
