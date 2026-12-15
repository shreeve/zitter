/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.InverseExamples

/-!
# A continuum from an ambiguous massive wave to a unique massless one

Keep a normalized, time-independent column made from two copies of
the Loss--Yau seed with real amplitude ratio r. Its current has the
same density at every r. The two rest weights agree at r = ±1.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {r s : ℝ}
private abbrev amp (r : ℝ) := (√(1 + r^2) * π)⁻¹
private abbrev wt (r : ℝ) (x : Spacetime) := amp r ^ 2 * (lossDen x)⁻¹ ^ 2

/-- The time-independent, normalized column with lower to upper
amplitude ratio r. The amplitudes are real. -/
def tiltWave (r : ℝ) : Spinor := lossWave 0 (amp r) (↑(amp r) * (r : ℂ))

/-- Current direction with the common positive radial factor removed. -/
def tiltVector (r : ℝ) (x : Spacetime) : Spacetime :=
  (1 + r^2) • basis 0 - (2*r) • hopfUnit x

private theorem amp_pos (r : ℝ) : 0 < amp r := by unfold amp; positivity

private theorem wt_pos (r : ℝ) (x : Spacetime) : 0 < wt r x := by
  have e := amp_pos r
  have h := lossDen_pos x
  exact mul_pos (sq_pos_of_pos e) (sq_pos_of_pos (inv_pos.mpr h))

private theorem amp_norm (r : ℝ) : ‖(amp r : ℂ)‖^2 + ‖↑(amp r) * (r : ℂ)‖^2 =
    amp r ^ 2 * (1 + r^2) := by
  rw [norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  ring

private theorem amp_norm_pi (r : ℝ) : amp r ^ 2 * (1 + r^2) = (π^2)⁻¹ := by
  have h : 0 < 1 + r^2 := by positivity
  unfold amp
  rw [inv_pow, mul_pow, Real.sq_sqrt h.le]
  field_simp

theorem tiltWave_smooth (r : ℝ) : ContDiff ℝ 2 (tiltWave r) := lossWave_smooth _ _ _

theorem tiltWave_base (hq : q ≠ 0) (r : ℝ) :
    DiracMatrixA 0 1 q (lossPotential q) (tiltWave r) := loss_dirac hq _ _ _

theorem tiltWave_charge (r t : ℝ) : chargeAt (tiltWave r) t = 1 := by
  rw [tiltWave, loss_charge, amp_norm, amp_norm_pi, inv_mul_cancel₀ (pow_ne_zero _ pi_pos.ne')]

theorem tiltWave_density (r : ℝ) (x : Spacetime) :
    waveCurrent (tiltWave r x) 0 = (π^2)⁻¹ * (lossDen x)⁻¹ ^ 2 := by
  rw [tiltWave, loss_density, amp_norm, amp_norm_pi]

theorem tiltWave_pos (r : ℝ) (x : Spacetime) : 0 < waveCurrent (tiltWave r x) 0 := by
  have p := lossDen_pos x
  rw [tiltWave_density]
  positivity

theorem tiltVector_zero (r : ℝ) (x : Spacetime) : tiltVector r x 0 = 1 + r^2 := by
  simp [tiltVector, basis, hopfUnit_zero]

theorem tiltVector_succ (r : ℝ) (x : Spacetime) (i : Fin 3) :
    tiltVector r x i.succ = -(2*r) * hopfUnit x i.succ := by
  simp [tiltVector, basis, Fin.succ_ne_zero]

theorem tiltWave_current (r : ℝ) (x : Spacetime) :
    waveCurrent (tiltWave r x) = wt r x • tiltVector r x := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [tiltWave, loss_density, amp_norm, Pi.smul_apply, smul_eq_mul, tiltVector_zero]
    unfold wt
    ring
  | succ j =>
    rw [tiltWave, loss_current, Pi.smul_apply, smul_eq_mul, tiltVector_succ, hopfUnit,
      Pi.smul_apply, smul_eq_mul]
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, wt]
    ring

theorem tiltWave_scalar (r : ℝ) (x : Spacetime) :
    scalarDensity (tiltWave r x) = wt r x * (1 - r^2) := by
  have e : CorrelationCircle.P.mulVec (tiltWave r x) = lossWave 0 (amp r) 0 x := by
    rw [(beta_sector_entries _).1]
    funext i
    fin_cases i <;> simp [tiltWave, lossWave, lossSeed]
  have h := (beta_weights (tiltWave r x)).1
  rw [e, loss_density, tiltWave, loss_density, amp_norm, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  unfold wt tiltWave
  linear_combination -2 * h

theorem tiltWave_square (r : ℝ) (x : Spacetime) :
    Q (waveCurrent (tiltWave r x)) = scalarDensity (tiltWave r x) ^ 2 := by
  rw [← massFrame_exact_iff, massFrame_pseudoscalar]
  change (sectorOverlap (tiltWave r x)).im = 0
  rw [tiltWave, loss_overlap]
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.smul_im, Complex.ofReal_im, smul_zero]

/-- Solve for both the mass and the potential. With charge q ≠ 0
fixed, every possible potential differs from the Loss--Yau one in
the direction of the current. The scalar coefficient is determined
except at r² = 1, where it can be an arbitrary real function. -/
theorem tiltWave_inverse (hq : q ≠ 0) :
    DiracMatrixA m 1 q a (tiltWave r) ↔
      ∀ y, ∃ d : ℝ, q • a y = q • lossPotential q y + d • tiltVector r y ∧
        m = (r^2 - 1) * d := by
  rw [same_spinor_iff (tiltWave_base hq r)]
  refine forall_congr' fun y => ?_
  dsimp only
  let w := q • lossPotential q y - q • a y
  let V := tiltVector r y
  have v : V 0 ≠ 0 := by rw [show V 0 = _ from tiltVector_zero r y]; positivity
  have t := (wt_pos r y).ne'
  rw [tiltWave_square, sub_self, mul_zero, and_iff_right rfl, tiltWave_scalar, tiltWave_current]
  simp only [Pi.smul_apply (wt r y), smul_eq_mul, zero_sub]
  change w 0 * (wt r y * (1-r^2)) + -m * (wt r y * V 0) = 0 ∧
    (∀ i, w i * (wt r y * V 0) = w 0 * (wt r y * V i)) ↔ _
  constructor
  · rintro ⟨e, f⟩
    refine ⟨-(w 0 / V 0), ?_, ?_⟩
    · rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
      change (w 0 / V 0) • V = w
      funext i
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff v]
      apply mul_left_cancel₀ t
      linear_combination -f i
    · rw [← neg_div, ← mul_div_assoc, eq_div_iff v]
      apply mul_left_cancel₀ t
      linear_combination -e
  · rintro ⟨d, h, rfl⟩
    have k : w = -(d • V) := by
      unfold w
      rw [h, sub_add_cancel_left]
    rw [k]
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · ring
    · intro i
      ring

private theorem amp_continuous : Continuous amp := by
  have h : Continuous (fun r : ℝ => √(1 + r^2) * π) := by fun_prop
  exact h.inv₀ fun r => by positivity

theorem tiltWave_pair (r : ℝ) (x : Spacetime) :
    tiltWave r x = amp r • lossWave 0 1 0 x + (amp r * r) • lossWave 0 0 1 x := by
  funext i
  fin_cases i <;> simp [tiltWave, lossWave, lossSeed, Complex.real_smul] <;> ring

/-- The input column depends continuously on the amplitude ratio,
including the lightlike endpoint. -/
theorem tiltWave_continuous (x : Spacetime) : Continuous (fun r => tiltWave r x) := by
  simp_rw [tiltWave_pair]
  exact (amp_continuous.smul continuous_const).add
    ((amp_continuous.mul continuous_id').smul continuous_const)

theorem tiltWave_readout (r : ℝ) (x : Spacetime) :
    coherenceMass (densityMatrix (tiltWave r x)) (densityJet (densityMatrix ∘ tiltWave r) x) =
      if r ^ 2 = 1 then some 0 else none := by
  rw [coherenceMass_dirac (tiltWave_base one_ne_zero r), tiltWave_square]
  have e : scalarDensity (tiltWave r x) = 0 ↔ r ^ 2 = 1 := by
    rw [tiltWave_scalar, mul_eq_zero, or_iff_right (wt_pos r x).ne', sub_eq_zero, eq_comm]
  simp [e, (tiltWave_pos r x).ne']

/-- Every entry of every first partial also varies continuously
with the ratio. No derivative in the external potential is used. -/
theorem tiltWave_jet_continuous (x : Spacetime) (i j k : Fin 4) :
    Continuous (fun r => densityJet (densityMatrix ∘ tiltWave r) x i j k) := by
  have l (z w : ℂ) := first_line
    ((lossWave_smooth 0 z w).differentiable (by decide)) x i
  let v (r : ℝ) := amp r • firstD (lossWave 0 1 0) i x +
      (amp r * r) • firstD (lossWave 0 0 1) i x
  have cv : Continuous v := (amp_continuous.smul continuous_const).add
    ((amp_continuous.mul continuous_id').smul continuous_const)
  have d (r : ℝ) :
      HasDerivAt (fun t : ℝ => tiltWave r (x + t • basis i)) (v r) 0 := by
    simp_rw [tiltWave_pair]
    exact ((l 1 0).const_smul (amp r)).add ((l 0 1).const_smul (amp r * r))
  simp only [fun r => densityJet_value (d r), Matrix.add_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]
  have a := continuous_pi_iff.mp (tiltWave_continuous x)
  have b := continuous_pi_iff.mp cv
  exact ((b j).mul (a k).star).add ((a j).mul (b k).star)

theorem tiltWave_examples :
    tiltWave 1 = lossClock 0 ∧ tiltVector 0 0 = basis 0 ∧
    tiltVector 1 0 = (2:ℝ) • (basis 0 - basis 3) ∧
    (∀ y, NullAt (tiltWave 1) y) ∧ (∀ y, ¬ NullAt (tiltWave 0) y) := by
  refine ⟨?_, ?_, ?_, fun y => ⟨tiltWave_pos _ _, ?_⟩, fun y h => ?_⟩
  · norm_num [tiltWave, lossClock, amp]
  · simp [tiltVector]
  · norm_num [tiltVector, hopfUnit_examples.1, smul_sub]
  · rw [tiltWave_square, tiltWave_scalar]
    simp
  · have d := h.2
    rw [tiltWave_square, tiltWave_scalar] at d
    simp [(wt_pos _ _).ne'] at d

end Zitter.SelfField
