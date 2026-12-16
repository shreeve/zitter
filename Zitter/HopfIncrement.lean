/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfLinear

/-!
# Raising the magnetic amplitude by two

Multiplying a spin-aligned spatial zero mode by a linear factor
produces a new zero mode. The derivative of the factor cancels
precisely the change of potential, for every pair of coefficients.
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

private abbrev α (i : Fin 3) := currentMatrix i.succ

set_option maxHeartbeats 2500000 in
-- Four complex identities of degree three, linear in both pairs of amplitudes.
theorem hopf_factor_action (a b z w : ℂ) (x : Spacetime) :
    ∑ i, (α i).mulVec ((Complex.I * hopfSlope a b x i) • lossSeed z w x) =
      (2 * (hopfNumerator a b x - b * lossDen x)) • lossSeed w z x := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [Fin.sum_univ_three, α, current_entries, A, standardCoeffs, lossSeed, hopfSlope,
      hopfNumerator, basis, lossDen, sq, Complex.mul_re, Complex.mul_im] <;> ring

/-- The two terms are the extra spatial derivative and the extra
connection after clearing the square of the denominator. -/
theorem hopf_increment (a b z w : ℂ) (x : Spacetime) :
    ∑ i, (α i).mulVec ((Complex.I * hopfSlope a b x i) • lossSeed z w x +
        (2 * hopfLinear a b x) • lossAxis x i.succ • lossSeed z w x) = 0 := by
  simp only [Matrix.mulVec_add, Finset.sum_add_distrib]
  rw [hopf_factor_action, ← hopfLinear_numerator]
  have h := loss_alignment z w x
  simp only [Matrix.mulVec_smul] at h ⊢
  rw [← Finset.smul_sum, h]
  rw [← Complex.coe_smul, Complex.ofReal_neg, smul_smul]
  module

theorem frame_lossSeed (z w : ℂ) (x : Spacetime) :
    (spinFrame x).mulVec (lossSeed z w x) = lossDen x • ![z, 0, w, 0] := by
  have p : lossSeed z w x = (spinFrame (-x)).mulVec ![z,0,w,0] := by
    funext i
    fin_cases i <;> simp [lossSeed, spinFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      <;> ring
  rw [p, Matrix.mulVec_mulVec, spinFrame_inv, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem lossSeed_iff (x : Spacetime) (u : Col) :
    (∃ z w, u = lossSeed z w x) ↔
      (spinFrame x).mulVec u 1 = 0 ∧ (spinFrame x).mulVec u 3 = 0 := by
  constructor
  · rintro ⟨z,w,rfl⟩
    simp [frame_lossSeed]
  rintro ⟨h,k⟩
  let v := (lossDen x)⁻¹ • (spinFrame x).mulVec u
  refine ⟨v 0, v 2, ?_⟩
  have e : ![v 0, 0, v 2, 0] = v := by
    funext i
    fin_cases i
    · rfl
    · exact (show v 1 = 0 by simp [v, h]).symm
    · rfl
    · exact (show v 3 = 0 by simp [v, k]).symm
  have b : (spinFrame x).mulVec (lossSeed (v 0) (v 2) x) = (spinFrame x).mulVec u := by
    rw [frame_lossSeed, e]
    exact smul_inv_smul₀ (lossDen_pos _).ne' _
  have p := congrArg (spinFrame (-x)).mulVec b
  simp only [Matrix.mulVec_mulVec, spinFrame_neg, Matrix.smul_mulVec, Matrix.one_mulVec] at p
  exact (smul_right_injective Col (lossDen_pos x).ne' p).symm

theorem smul_lossSeed (c z w : ℂ) (x : Spacetime) :
    c • lossSeed z w x = lossSeed (c*z) (c*w) x := by
  funext i
  fin_cases i <;> simp [lossSeed, mul_assoc]

end Zitter.SelfField
