/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainMoment
import Zitter.VectorPolynomial

/-!
# Exact Laplace integrals of polynomial enclosures

Generate the rational integral of (t + p(exp(-t)))^n exp(-2t) for any
rational polynomial p and any natural n. The binomial expansion and
factorial integrals justify each step of the arithmetic certificate.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

open Zitter.VectorMoment.Poly

namespace Laplace

def power (p : Coeff) : ℕ → Coeff
  | 0 => [1]
  | n+1 => times p (power p n)

theorem power_value (p : Coeff) (x : ℝ) (n : ℕ) : value (power p n) x = value p x ^ n := by
  induction n with
  | zero => simp [power, value]
  | succ n ih => rw [power, value_times, ih, pow_succ']

def weighted (m : ℕ) : Coeff → ℕ → ℚ
  | [], _ => 0
  | a :: p, j => a * m.factorial / ((j:ℚ)+2)^(m+1) + weighted m p (j+1)

private theorem monomials (m : ℕ) (p : Coeff) (j : ℕ) :
    let f := fun t : ℝ => t^m * exp (-((j:ℝ)+2)*t) * value p (exp (-t))
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = (weighted m p j : ℝ) := by
  induction p generalizing j with
  | nil => simp [value, weighted]
  | cons a p ih =>
    have e (t : ℝ) : t^m * exp (-((j:ℝ)+2)*t) * value (a :: p) (exp (-t)) =
        t^m * exp (-((j:ℝ)+2)*t) * a +
        t^m * exp (-(((j+1:ℕ):ℝ)+2)*t) * value p (exp (-t)) := by
      rw [value, Nat.cast_succ,
        show -((j:ℝ)+1+2)*t = -((j:ℝ)+2)*t + -t by ring, exp_add]
      ring
    have h : 0 < (j:ℝ)+2 := by positivity
    have f := (gamma_int h m).mul_const (a:ℝ)
    have g := ih (j+1)
    dsimp only
    simp_rw [e]
    refine ⟨f.add g.1, ?_⟩
    rw [integral_add f g.1, g.2, integral_mul_const, gamma_area h, weighted]
    push_cast
    ring

/-- Rational arithmetic only. -/
def total (p : Coeff) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n+1), weighted m (power p (n-m)) 0 * n.choose m

theorem polynomial_integral (p : Coeff) (n : ℕ) :
    let f := fun t : ℝ => (t + value p (exp (-t)))^n * exp (-2*t)
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = (total p n : ℝ) := by
  let F (m : ℕ) (t : ℝ) :=
    t^m * exp (-((↑(0:ℕ):ℝ)+2)*t) * value (power p (n-m)) (exp (-t)) * n.choose m
  have i (m : ℕ) : IntegrableOn (F m) (Ioi 0) :=
    (monomials m (power p (n-m)) 0).1.mul_const _
  have e : (fun t : ℝ => (t + value p (exp (-t)))^n * exp (-2*t)) =
      fun t : ℝ => ∑ m ∈ Finset.range (n+1), F m t := by
    funext t
    rw [add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    unfold F
    rw [power_value, Nat.cast_zero, zero_add]
    ring
  dsimp only
  rw [e]
  refine ⟨integrable_finsetSum _ (fun m _ => i m), ?_⟩
  rw [integral_finsetSum _ (fun m _ => i m), total, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold F
  rw [integral_mul_const, (monomials m (power p (n-m)) 0).2, Rat.cast_mul,
    Rat.cast_natCast]

end Laplace

end Zitter.BubbleChain
