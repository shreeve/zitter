/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainPolynomial
import Zitter.ChainQuadrature

/-!
# A rational certificate for the electron at six loops

The fifth power of the full one-loop response occurs with five bubbles.
Both integral bounds use the same logarithmic coordinate as the turning
point analysis. No sampled values enter the certificate.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

open Zitter.VectorMoment.Poly Laplace

private def below : Coeff := [-5/3, 27/10, -7/5, 11/30]
private def above : Coeff := [-5/3, 4, -16/3, 14/3, -2, 1/3]

private theorem below_check : (788/10000 : ℚ) < total below 5 := by decide +kernel
private theorem above_check : total above 5 < (871/10000 : ℚ) := by decide +kernel

private theorem below_value (t : ℝ) :
    t + value below (exp (-t)) =
      t - (param t + 3/10 * param t^2 + 11/30 * param t^3) := by
  norm_num [value, below, param]
  ring

private theorem above_value (t : ℝ) :
    t + value above (exp (-t)) =
      t - (param t + (param t^4 + param t^5)/3) := by
  norm_num [value, above, param]
  ring

/-- Fifth raw moment for the electron alone, before multiplying by
α⁶/(3⁵π⁶). The lower polynomial is allowed to change sign. -/
theorem fifth_electron : moment electron 5 ∈ Ioo (0.0788 : ℝ) 0.0871 := by
  have a := polynomial_integral below 5
  have b := polynomial_integral above 5
  have i := moment_int electron 5
  have l : 0.0788 < (total below 5 : ℝ) := by
    have h : ((788/10000 : ℚ) : ℝ) < (total below 5 : ℝ) := by exact_mod_cast below_check
    push_cast at h
    linarith
  have u : (total above 5 : ℝ) < 0.0871 := by
    have h : (total above 5 : ℝ) < ((871/10000 : ℚ) : ℝ) := by exact_mod_cast above_check
    push_cast at h
    linarith
  have m : StrictMono (fun x : ℝ => x^5) :=
    (by decide : Odd 5).strictMono_pow
  constructor
  · rw [← a.2] at l
    refine l.trans_le (setIntegral_mono_on a.1 i measurableSet_Ioi ?_)
    intro t ht
    rw [below_value]
    exact mul_le_mul_of_nonneg_right (m.monotone (electron_profile ht).1) (exp_pos _).le
  rw [← b.2] at u
  refine lt_of_le_of_lt (setIntegral_mono_on i b.1 measurableSet_Ioi ?_) u
  intro t ht
  rw [above_value]
  exact mul_le_mul_of_nonneg_right (m.monotone (electron_profile ht).2) (exp_pos _).le

end Zitter.BubbleChain
