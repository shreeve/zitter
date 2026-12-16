/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainSpeed

/-!
# Dispersion for the summed lepton polarization at every positive order

Construct the spectral weight, including mixed species. Combining all
unit-charge species before taking the power is essential. Positivity
is never required of the resulting density.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


variable (S : Species) (α : ℝ) {u v x : ℝ}

/-- Dimensionless spacelike polarization. Momentum x is in units mₑ². -/
def response (x : ℝ) := ∑ i, α/(3*π) * vpLog (S.d i*x)

/-- The linear cut density in the inverse mass coordinate. -/
def combined (u : ℝ) := ∑ i, α/(3*π) * Cut.pair (S.d i) u

/-- Signed density of a power, prior to restoring the mass Jacobian. -/
def spectrum (n : ℕ) := Cut.signed (combined S α) n

theorem combined_cont : Continuous (combined S α) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (Cut.continuous_pair (S.d i))

private def size : ℝ := ∑ i, |α/(3*π)| * (2 + 2 * √(4 / S.d i))

private theorem nonneg : 0 ≤ size S α :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem bounded (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |combined S α u| ≤ size S α := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Cut.pair_bound (S.bounds i).1 hu.1).trans
    (le_add_of_nonneg_right (by positivity))) (abs_nonneg _)

private theorem modulus (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    |combined S α u - combined S α v| ≤ size S α * √|u - v| := by
  rw [combined, combined, size, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Cut.pair_modulus (S.bounds i).1 hu.1 hv.1).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (sqrt_nonneg _)))
      (abs_nonneg _)

theorem spectral_meas (n : ℕ) : Measurable (spectrum S α n) :=
  Cut.signed_meas n (combined_cont S α)

theorem spectral_int (n : ℕ) : IntegrableOn (spectrum S α n) (Icc 0 1) :=
  Cut.signed_int (combined_cont S α) (nonneg S α) (bounded S α) (modulus S α) n

theorem linear_dispersion (hx : 0 < x) :
    (∫ u in Icc (0 : ℝ) 1, combined S α u / (u+1/x)) = response S α x := by
  have p : ContinuousOn (fun u : ℝ => u+1/x) (Icc 0 1) := by fun_prop
  have q (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : u+1/x ≠ 0 :=
    (add_pos_of_nonneg_of_pos hu.1 (by positivity)).ne'
  have i (j : Fin S.count) :
      IntegrableOn (fun u : ℝ => α/(3*π) * Cut.pair (S.d j) u / (u+1/x)) (Icc 0 1) :=
    ((continuous_const.mul (Cut.continuous_pair (S.d j))).continuousOn.div p q).integrableOn_Icc
  simp only [combined, Finset.sum_div, response]
  rw [integral_finsetSum _ (fun j _ => i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_div_assoc, integral_const_mul, Cut.pair_dispersion (S.bounds j) hx]

/-- No mass splitting, equal-mass assumption, or model for a power of the cut. -/
theorem chain_dispersion {n : ℕ} (hn : 0 < n) (hx : 0 < x) :
    response S α x ^ n = ∫ u in Icc (0 : ℝ) 1, spectrum S α n u / (u+1/x) := by
  rw [← linear_dispersion S α hx]
  exact Cut.dispersion (combined_cont S α) (nonneg S α) (bounded S α) (modulus S α)
    (by positivity) hn

end Zitter.BubbleChain
