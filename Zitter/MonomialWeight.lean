/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfFlux

/-!
# Norms of all homogeneous Hopf monomials

Integrate in the physical spatial measure. A uniform measure on the
three-sphere would give different weights. The two exponents a,b
refer to ξ and η respectively, so that the degree is a + b.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real


private def densityTerm (a b : ℕ) (x : Space) : ℝ :=
  let u := ‖hopfU (slice 0 x)‖ ^ 2
  radialWeight 1 x ^ 2 * (u ^ a * (1 - u) ^ b)

/-- Squared spatial norm of ξ^a η^b times the common spinor seed.
There is no π normalization in this definition. -/
def monomialWeight (a b : ℕ) : ℝ := ∫ x, densityTerm a b x

private theorem term_int (a b : ℕ) : Integrable (densityTerm a b) :=
  hopf_test_integrable (f := fun u => u ^ a * (1 - u) ^ b) (by fun_prop)

private theorem term_eq (a b : ℕ) (x : Space) :
    densityTerm a b x =
      ‖hopfU (slice 0 x) ^ a * hopfV (slice 0 x) ^ b‖ ^ 2 * radialWeight 1 x ^ 2 := by
  simp only [densityTerm,sub_eq_iff_eq_add.mpr
    ((hopf_coordinates (slice 0 x)).symm.trans (add_comm _ _)),norm_mul,norm_pow,mul_pow]
  ring

theorem monomialWeight_integral (a b : ℕ) :
    monomialWeight a b =
      ∫ x, ‖hopfU (slice 0 x) ^ a * hopfV (slice 0 x) ^ b‖ ^ 2 * radialWeight 1 x ^ 2 := by
  simp_rw [monomialWeight,term_eq]

theorem monomialWeight_split (a b : ℕ) :
    monomialWeight a (b+1) + monomialWeight (a+1) b = monomialWeight a b := by
  rw [monomialWeight,monomialWeight,monomialWeight,← integral_add (term_int _ _) (term_int _ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [densityTerm,pow_succ]
  ring

private theorem derivative_term (a b : ℕ) (u : ℝ) :
    let f := fun z : ℝ => z ^ a * (1-z) ^ b
    (1 - 3*u) * f u + 2*u*(1-u) * deriv f u =
      (2*a+1 : ℝ) * (u^a * (1-u)^(b+1)) - (2*(b+1) : ℝ) * (u^(a+1) * (1-u)^b) := by
  intro f
  have h := (hasDerivAt_pow a u).fun_mul (((hasDerivAt_id' u).const_sub 1).fun_pow b)
  unfold f
  rw [h.deriv]
  cases a <;> cases b <;>
    simp only [Nat.cast_zero,Nat.cast_succ,Nat.add_sub_cancel,pow_succ,pow_zero] <;> ring

/-- Adjacent weights within one degree. The factor multiplying
the lower power of η is even, while the opposite one is odd. -/
theorem monomialWeight_balance (a b : ℕ) :
    (2*a+1 : ℝ) * monomialWeight a (b+1) =
      (2*(b+1) : ℝ) * monomialWeight (a+1) b := by
  let f := fun u : ℝ => u ^ a * (1-u) ^ b
  have h := hopf_weight_balance (f := f) (by unfold f; fun_prop)
  dsimp only at h
  rw [← sub_eq_zero,monomialWeight,monomialWeight,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((term_int _ _).const_mul _) ((term_int _ _).const_mul _)]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  unfold f
  rw [derivative_term a b]
  simp only [densityTerm]
  ring

theorem monomialWeight_pure (a : ℕ) :
    (2*a+1 : ℝ) * monomialWeight a 0 = π ^ 2 := by
  induction a with
  | zero =>
    simpa [monomialWeight,densityTerm] using radial_weight_moments.1
  | succ a ih =>
    push_cast
    linear_combination ih - monomialWeight_balance a 0 +
      (2*a+1 : ℝ) * monomialWeight_split a 0

/-- The full answer in double factorials. At a = 0 we use 0!! = 1. -/
theorem monomialWeight_exact (a b : ℕ) :
    monomialWeight a b =
      π^2 * (2*a-1).doubleFactorial * (2*b).doubleFactorial /
        (2*(a+b)+1).doubleFactorial := by
  have p (n : ℕ) : (0:ℝ) < n.doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos n
  have d (n : ℕ) : (2*n+1).doubleFactorial = (2*n+1) * (2*n-1).doubleFactorial := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [show 2*(n+1)+1 = 2*n+1+2 by omega,show 2*(n+1)-1 = 2*n+1 by omega,
        Nat.doubleFactorial_add_two]
  induction b with
  | zero =>
    simp only [Nat.add_zero]
    rw [d,show Nat.doubleFactorial (2*0) = 1 by rfl,Nat.cast_mul,Nat.cast_one]
    push_cast
    have h := p (2*a-1)
    field_simp
    linear_combination monomialWeight_pure a
  | succ b ih =>
    have h : (2*((a:ℝ)+b)+3) * monomialWeight a (b+1) =
        (2*(b+1) : ℝ) * monomialWeight a b := by
      linear_combination monomialWeight_balance a b +
        (2*(b+1) : ℝ) * monomialWeight_split a b
    rw [ih] at h
    rw [show 2*(b+1) = 2*b+2 by omega,show 2*(a+(b+1))+1 = 2*(a+b)+1+2 by omega,
      Nat.doubleFactorial_add_two,Nat.doubleFactorial_add_two,Nat.cast_mul,Nat.cast_mul]
    push_cast
    have q := p (2*(a+b)+1)
    field_simp at h ⊢
    linear_combination h

theorem monomialWeight_pos (a b : ℕ) : 0 < monomialWeight a b := by
  have p (n : ℕ) : (0:ℝ) < n.doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos n
  rw [monomialWeight_exact]
  exact div_pos (mul_pos (mul_pos (by positivity) (p _)) (p _)) (p _)

/-- The three norms at the first ambiguous strength. Swapping
the two coordinates does not preserve the physical measure. -/
theorem monomialWeight_quadratic :
    monomialWeight 2 0 = π^2/5 ∧ monomialWeight 1 1 = 2*π^2/15 ∧
    monomialWeight 0 2 = 8*π^2/15 ∧ monomialWeight 0 2 ≠ monomialWeight 2 0 := by
  have e := monomialWeight_pure 2
  have f := monomialWeight_balance 1 0
  have g := monomialWeight_balance 0 1
  norm_num at e f g
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  intro h
  linarith [sq_pos_of_pos pi_pos]

end Zitter.SelfField
