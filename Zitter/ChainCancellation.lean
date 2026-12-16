/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainSpectrum

/-!
# Forced cancellations in the dispersion density

A power of a once-subtracted response vanishes to high order at zero
momentum. For any integrable representing density, the first n-1 inverse
moments at power n must vanish and the next one is fixed. This tests the
signs and subtraction convention independently of the boundary formula.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {f g : ℝ → ℝ} {x : ℝ}

/-- Test the kth inverse-mass moment with a spacelike denominator. -/
def test (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :=
  ∫ v in Icc (0 : ℝ) 1, f v * v^k / (1+v*x)

theorem test_int (i : IntegrableOn f (Icc 0 1)) (k : ℕ) (hx : 0 ≤ x) :
    IntegrableOn (fun v => f v * v^k / (1+v*x)) (Icc 0 1) := by
  refine i.norm.mono' ?_ ?_
  · simp only [div_eq_mul_inv]
    exact (i.aestronglyMeasurable.mul
      (show Measurable (fun v : ℝ => v^k) by fun_prop).aestronglyMeasurable).mul
      (show Measurable (fun v : ℝ => (1+v*x)⁻¹) by fun_prop).aestronglyMeasurable
  filter_upwards [interior_ae] with v hv
  have a := hv.1
  have b := pow_le_one₀ hv.1.le hv.2.le (n := k)
  rw [norm_div, norm_mul, Real.norm_of_nonneg (pow_nonneg hv.1.le k),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1+v*x)]
  exact (div_le_self (by positivity)
    (le_add_of_nonneg_right (mul_nonneg a.le hx))).trans
    (mul_le_of_le_one_right (norm_nonneg _) b)

theorem test_zero (f : ℝ → ℝ) (k : ℕ) :
    test f k 0 = ∫ v in Icc (0 : ℝ) 1, f v * v^k := by simp [test]

private theorem test_limit (i : IntegrableOn f (Icc 0 1)) (k : ℕ) :
    Tendsto (test f k) (𝓝[>] 0) (𝓝 (test f k 0)) := by
  unfold test
  refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖f v‖) ?_ ?_ i.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (test_int i k (show 0 < x from hx).le).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have y : 0 < x := hx
    filter_upwards [interior_ae] with v hv
    have a := hv.1
    rw [norm_div, norm_mul, Real.norm_of_nonneg (pow_nonneg hv.1.le k),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1+v*x)]
    exact (div_le_self (by positivity)
      (le_add_of_nonneg_right (mul_nonneg a.le y.le))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ a.le hv.2.le))
  refine Eventually.of_forall fun v => ?_
  have e : ContinuousAt (fun x : ℝ => f v * v^k / (1+v*x)) 0 := by fun_prop (disch := norm_num)
  exact e.continuousWithinAt

private theorem test_step (i : IntegrableOn f (Icc 0 1)) (k : ℕ) (hx : 0 < x) :
    test f k x + x * test f (k+1) x = test f k 0 := by
  rw [test_zero,test,test, ← integral_const_mul, ← integral_add (test_int i k hx.le)
    ((test_int i (k+1) hx.le).const_mul x)]
  refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
  have a := hv.1
  field_simp
  ring

private theorem scale (f : ℝ → ℝ) (hx : 0 < x) :
    (∫ v in Icc (0 : ℝ) 1, f v / (v + 1 / x)) = x * test f 0 x := by
  rw [test, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
  have a := hv.1
  rw [pow_zero, mul_one]
  field_simp
  ring

variable {n : ℕ} (i : IntegrableOn f (Icc 0 1)) (j : IntegrableOn g (Icc 0 1))
  (rep : ∀ x > 0, (∫ v in Icc (0 : ℝ) 1, f v / (v + 1 / x)) ^ (n + 1) =
    ∫ v in Icc (0 : ℝ) 1, g v / (v + 1 / x))

include i j in
private theorem extend {k : ℕ}
    (a : ∀ x > 0, test g k x = (-1) ^ k * x ^ (n - k) * test f 0 x ^ (n + 1)) :
    ∀ x ≥ 0, test g k x = (-1) ^ k * x ^ (n - k) * test f 0 x ^ (n + 1) := by
  intro x hx
  rcases hx.eq_or_lt with h|h
  · subst x
    have z : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique (test_limit j _)
    refine (((z.pow (n-k)).const_mul ((-1:ℝ)^k)).mul
      ((test_limit i 0).pow (n+1))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (a x hx).symm
  exact a x h

include i j rep in
private theorem formula {k : ℕ} (hk : k ≤ n) :
    ∀ x ≥ 0, test g k x = (-1)^k * x^(n-k) * test f 0 x ^ (n + 1) := by
  induction k with
  | zero =>
    have alt (x : ℝ) (hx : 0 < x) : test g 0 x = (-1)^0 * x^(n-0) * test f 0 x^(n + 1) := by
      have p := rep x hx
      rw [scale f hx, scale g hx, mul_pow, pow_succ' x] at p
      rw [pow_zero,one_mul,Nat.sub_zero]
      exact mul_left_cancel₀ hx.ne' (by rw [← p,mul_assoc])
    exact extend i j (n := n) alt
  | succ k ih =>
    have old := ih (by omega)
    have vanish := old 0 le_rfl
    rw [zero_pow (by omega : n-k ≠ 0),mul_zero,zero_mul] at vanish
    have alt (x : ℝ) (hx : 0 < x) :
        test g (k+1) x = (-1)^(k+1) * x^(n-(k+1)) * test f 0 x^(n + 1) := by
      have p := test_step j k hx
      rw [vanish, old x hx.le, show n-k = n-(k+1)+1 by omega,pow_succ x] at p
      apply mul_left_cancel₀ hx.ne'
      rw [pow_succ (-1:ℝ) k]
      linarith only [p]
    exact extend i j (n := n) alt

include i j rep in
/-- The first n inverse moments of a density for power n+1 vanish.
The first surviving moment alternates in sign. -/
theorem cancellations :
    (∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v^k) = 0) ∧
    (∫ v in Icc (0 : ℝ) 1, g v * v^n) =
      (-1)^n * (∫ v in Icc (0 : ℝ) 1, f v)^(n+1) := by
  constructor
  · intro k hk
    rw [← test_zero, formula i j rep hk.le 0 le_rfl, zero_pow (by omega : n-k ≠ 0),
      mul_zero, zero_mul]
  rw [← test_zero, formula i j rep (le_refl n) 0 le_rfl, test_zero]
  simp

end Cut

end Zitter.BubbleChain
