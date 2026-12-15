/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfIncrement

/-!
# The product rule for magnetic modes

No division by the wave or the raising factor. The new equation
therefore holds at the nodal sets as well as away from them.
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

theorem firstD_times_spinor {f : Spacetime → ℂ} (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ)
    (x : Spacetime) (i : Fin 4) :
    firstD (fun z => f z • ψ z) i x =
      firstD f i x • ψ x + f x • firstD ψ i x := by
  have e := (first_line (hf.differentiable one_ne_zero) x i).smul
    (first_line (hψ.differentiable one_ne_zero) x i)
  rw [add_comm]
  simpa only [zero_smul, add_zero] using!
    (first_line ((hf.smul hψ).differentiable one_ne_zero) x i).unique e

theorem hopf_potential_entry (hq : q ≠ 0) (g : ℝ) (x : Spacetime) (i : Fin 3) :
    q * η i.succ * hopfPotential q g x i.succ =
      -(g * lossAxis x i.succ / lossDen x ^ 2) := by
  have b : η i.succ = -1 := by fin_cases i <;> rfl
  simp only [b, hopfPotential, lossPotential, Pi.smul_apply, smul_eq_mul]
  have p := lossDen_pos x
  field_simp

private theorem hopf_step_momentum (hq : q ≠ 0) (hψ : ContDiff ℝ 1 ψ)
    (g : ℝ) (a b : ℂ) (i : Fin 3) (x : Spacetime) :
    let f := hopfLinear a b
    (lossDen x : ℂ) ^ 2 • pauliMomentum q (hopfPotential q (g+2))
        (fun z => f z • ψ z) i x =
      ((lossDen x : ℂ) ^ 2 * f x) • pauliMomentum q (hopfPotential q g) ψ i x +
      ((Complex.I * hopfSlope a b x i) • ψ x +
        (2 * f x) • lossAxis x i.succ • ψ x) := by
  intro f
  have hf : ContDiff ℝ 1 f := (hopfLinear_smooth a b).of_le (by decide)
  have he : (lossDen x : ℂ) ^ 2 * firstD f i.succ x = hopfSlope a b x i :=
    hopfLinear_slope a b x i
  simp only [pauliMomentum, kineticColumn, firstD_times_spinor hf hψ,
    hopf_potential_entry hq, ← he]
  funext j
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
  have h := Complex.ofReal_ne_zero.mpr (lossDen_pos x).ne'
  push_cast
  field_simp
  ring

theorem hopf_raise (hq : q ≠ 0) (hψ : ContDiff ℝ 1 ψ)
    (zero : spatialAction q (hopfPotential q g) ψ x = 0)
    (aligned : ∃ z w, ψ x = lossSeed z w x) (a b : ℂ) :
    spatialAction q (hopfPotential q (g+2)) (fun z => hopfLinear a b z • ψ z) x = 0 := by
  obtain ⟨z,w,e⟩ := aligned
  let f := hopfLinear a b
  let α (i : Fin 3) := currentMatrix i.succ
  have inc :
      ∑ i, (α i).mulVec ((Complex.I * hopfSlope a b x i) • ψ x +
        (2 * f x) • lossAxis x i.succ • ψ x) = 0 := by
    rw [e]
    exact hopf_increment a b z w x
  rw [spatialAction, neg_eq_zero] at zero ⊢
  apply (smul_right_injective Col (pow_ne_zero 2
    (Complex.ofReal_ne_zero.mpr (lossDen_pos x).ne')))
  dsimp only
  rw [smul_zero, Finset.smul_sum]
  have d (i : Fin 3) := hopf_step_momentum hq hψ g a b i x
  simp only [pauliMomentum] at d
  simp only [← Matrix.mulVec_smul, d, Matrix.mulVec_add, Finset.sum_add_distrib]
  simp only [α, f, Matrix.mulVec_add, Finset.sum_add_distrib] at inc
  simp only [Matrix.mulVec_smul, ← Finset.smul_sum, zero, smul_zero, zero_add] at inc ⊢
  exact inc

end Zitter.SelfField
