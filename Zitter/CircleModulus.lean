/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FibreSpectrum

/-!
# Constant modulus of a polynomial on a rotating circle

On that circle multiplication by X^d turns the conjugate
of a polynomial of degree d into a polynomial. The product
identity on infinitely many points then holds everywhere.
A divisor of a power of X is a monomial up to a nonzero scalar.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial
variable {p : Polynomial ℂ} {z : ℂ} {ω : ℝ}

private theorem conjugate_circle (p : Polynomial ℂ) (z : ℂ) :
    ∃ q : Polynomial ℂ, ∀ w : ℂ, ‖w‖ = ‖z‖ →
      q.eval w = star (p.eval w) * w ^ p.natDegree := by
  let d := p.natDegree
  let f (i : ℕ) := C (star (p.coeff i) * (star z * z)^i) * (X:Polynomial ℂ)^(d-i)
  refine ⟨∑ i ∈ Finset.range (d+1), f i,fun w hw => ?_⟩
  have e : star z * z = star w * w := by rw [← complex_sq_eq,← complex_sq_eq,hw]
  rw [eval_finsetSum,eval_eq_sum_range' (show p.natDegree < d+1 from Nat.lt_succ_self _),
    star_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  unfold f
  rw [eval_mul,eval_C,eval_pow,eval_X,e,mul_pow,star_mul,star_pow]
  change _ = _ * w^d
  conv_rhs => rhs; rw [← Nat.add_sub_of_le h,pow_add]
  ring

/-- A nonvanishing constant-modulus polynomial on one nonzero
circle has just one nonzero coefficient. -/
theorem ring_constant_modulus (hω : 0 < ω) (hz : z ≠ 0) (hp : p.eval z ≠ 0)
    (h : ∀ t, ‖p.eval (ringPoint z ω t)‖ = ‖p.eval z‖) :
    ∃ u : ℂ, u ≠ 0 ∧ p = C u * X ^ p.natDegree := by
  obtain ⟨q,b⟩ := conjugate_circle p z
  have e : p*q = C (star (p.eval z) * p.eval z) * X ^ p.natDegree := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (ringPoint_infinite hω hz).mono
    rintro _ ⟨t,rfl⟩
    have a : ‖ringPoint z ω t‖ = ‖z‖ := by rw [ringPoint,norm_mul,helixPhase_norm,mul_one]
    have m : star (p.eval (ringPoint z ω t)) * p.eval (ringPoint z ω t) =
        star (p.eval z) * p.eval z := by rw [← complex_sq_eq,← complex_sq_eq,h]
    rw [mem_ofPred_eq,eval_mul,b _ a,eval_mul,eval_C,eval_pow,eval_X,← m]
    ring
  have u : IsUnit (C (star (p.eval z) * p.eval z)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero (star_ne_zero.mpr hp) hp))
  obtain ⟨i,_,a⟩ := (dvd_prime_pow (Polynomial.prime_X (R:=ℂ)) p.natDegree).mp
    (u.dvd_mul_left.mp (show p ∣ _ from ⟨q,e.symm⟩))
  obtain ⟨c,k⟩ := a.symm
  obtain ⟨r,hr,w⟩ := Polynomial.isUnit_iff.mp c.isUnit
  have n := hr.ne_zero
  rw [← w,mul_comm] at k
  refine ⟨r,n,?_⟩
  rw [← k,natDegree_C_mul n,natDegree_X_pow]

end Zitter.SelfField
