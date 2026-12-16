/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VectorPolynomial

/-!
# Logarithmic moments of rational polynomials

We integrate x P(x) times -log x. The extra x removes the endpoint
singularity, so continuity and the fundamental theorem suffice.
-/

noncomputable section
namespace Zitter.VectorMoment.Poly
open Set Real MeasureTheory

def logArea : Coeff → ℕ → ℚ
  | [], _ => 0
  | a :: p, j => a / (j+2 : ℚ)^2 + logArea p (j+1)

private theorem cont (j : ℕ) : Continuous (fun x : ℝ => x^(j+1) * (-log x)) := by
  have e (x : ℝ) : x^(j+1) * (-log x) = -(x^j * (x*log x)) := by rw [pow_succ]; ring
  simp_rw [e]
  fun_prop

private theorem single (j : ℕ) :
    (∫ x : ℝ in 0..1, x^(j+1) * (-log x)) = 1/((j : ℝ)+2)^2 := by
  let F (x : ℝ) := x^(j+2)/((j : ℝ)+2)^2 - x^(j+1)*(x*log x)/((j : ℝ)+2)
  have c : Continuous F := by unfold F; fun_prop
  have d (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt F (x^(j+1)*(-log x)) x := by
    have h := hasDerivAt_id' x
    refine (((h.fun_pow (j+2)).div_const _).sub
      (((h.fun_pow (j+1)).fun_mul (hasDerivAt_mul_log hx.1.ne')).div_const _)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_one,
      show j+2-1 = j+1 by lia]
    rw [pow_succ x j]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    c.continuousOn d ((cont j).intervalIntegrable _ _)]
  simp [F]

private theorem value_log (p : Coeff) (j : ℕ) :
    (∫ x : ℝ in 0..1, x^(j+1)*(-log x)*value p x) = (logArea p j : ℝ) := by
  induction p generalizing j with
  | nil => simp [value, logArea]
  | cons a p ih =>
    have e (x : ℝ) : x^(j+1)*(-log x)*value (a::p) x =
        x^(j+1)*(-log x)*(a : ℝ) + x^(j+1+1)*(-log x)*value p x := by
      rw [value,pow_succ x (j+1)]
      ring
    simp_rw [e]
    have c : Continuous (fun x : ℝ => x^(j+1)*(-log x)*(a : ℝ)) :=
      (cont j).mul continuous_const
    have k : Continuous (fun x : ℝ => x^(j+1+1)*(-log x)*value p x) :=
      (cont (j+1)).mul (value_cont p)
    rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) (k.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, single, ih, logArea]
    push_cast
    ring

theorem log_integral (p : Coeff) :
    (∫ x : ℝ in Ioo 0 1, x*value p x*(-log x)) = (logArea p 0 : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← value_log]
  apply intervalIntegral.integral_congr
  intro x _
  ring

end Zitter.VectorMoment.Poly
