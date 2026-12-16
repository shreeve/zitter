/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainSigns

/-!
# Polynomial tests for a signed dispersion integral

A signed density with its first n moments zero acts on polynomials
of degree at most n, after division by a spacelike denominator,
as a multiple of evaluation at the pole outside the interval.
This elementary identity exposes the conditioning of the integral.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Polynomial

variable {g : ℝ → ℝ} {x : ℝ} {n : ℕ}

/-- Integrability with an arbitrary nonnegative power of inverse mass. -/
theorem weighted_int (i : IntegrableOn g (Icc 0 1)) (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun v => g v / (v + 1/x) * v^k) (Icc 0 1) := by
  apply ((test_int i k hx.le).const_mul x).congr
  filter_upwards [interior_ae] with v hv
  have a := hv.1
  change x * (g v * v^k / (1+v*x)) = g v / (v + 1/x) * v^k
  field_simp
  ring

theorem kernel_int (i : IntegrableOn g (Icc 0 1)) (hx : 0 < x) :
    IntegrableOn (fun v => g v / (v + 1/x)) (Icc 0 1) := by
  simpa using weighted_int i hx 0

variable (i : IntegrableOn g (Icc 0 1)) (hx : 0 < x)
  (vanish : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0)

include i hx vanish in
theorem at_monomial {k : ℕ} (hk : k ≤ n) :
    (∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x) * v^k) =
      (-1/x)^k * ∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := vanish k hk
    have b := ih (Nat.le_of_succ_le hk)
    rw [pow_succ' (-1/x),mul_assoc,← b]
    have eq : (∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x) * v^(k+1)) +
        1/x * (∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x) * v ^ k) = 0 := by
      rw [← integral_const_mul, ← integral_add (weighted_int i hx (k+1))
        ((weighted_int i hx k).const_mul (1/x))]
      refine Eq.trans ?_ a
      refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
      have c := hv.1
      field_simp
      ring
    rw [neg_div,neg_mul]
    exact eq_neg_of_add_eq_zero_left eq

include i hx vanish in
/-- A low-degree polynomial tests the value outside the integration interval. -/
theorem at_polynomial {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (∫ v in Icc (0 : ℝ) 1, p.eval v * (g v / (v + 1/x))) =
      p.eval (-1/x) * ∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x) := by
  have e (v : ℝ) : p.eval v * (g v / (v + 1/x)) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (g v / (v + 1/x) * v^k) := by
    rw [eval_eq_sum_range,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun k _ => (weighted_int i hx k).const_mul (p.coeff k)),
    eval_eq_sum_range,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_const_mul, at_monomial i hx vanish
    ((Finset.mem_range_succ_iff.mp hk).trans hp),mul_assoc]

include i hx vanish in
/-- Absolute integral divided by the magnitude of the answer must
dominate every bounded polynomial test. -/
theorem conditioning {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (bound : ∀ v ∈ Icc (0 : ℝ) 1, g v ≠ 0 → |p.eval v| ≤ 1) :
    |p.eval (-1/x)| * |∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x)| ≤
      ∫ v in Icc (0 : ℝ) 1, |g v / (v + 1/x)| := by
  have a := kernel_int i hx
  rw [← abs_mul,← at_polynomial i hx vanish hp]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae ?_ a.abs ?_)
  · exact (a.continuousOn_mul p.continuous.continuousOn isCompact_Icc).abs
  filter_upwards [interior_ae] with v hv
  change |p.eval v * (g v / (v + 1/x))| ≤ |g v / (v + 1/x)|
  rw [abs_mul]
  by_cases z : g v = 0
  · simp [z]
  exact mul_le_of_le_one_left (abs_nonneg _) (bound _ ⟨hv.1.le,hv.2.le⟩ z)

end Cut

end Zitter.BubbleChain
