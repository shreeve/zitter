/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainMoment
import Zitter.ElectronDiagram

/-!
# Identification with the magnetic integral

Identify the moments with the standard spacelike expression for the
selected family. ChainReading derives this same expression from the
contracted Euclidean tensors and the regulated real-energy vertex. The
cases n = 0 and n = 1 also agree with the earlier individual results.
No infinite sum of diagrams is assumed.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable (S : Species) {α : ℝ}

private theorem param_image : param '' Ioi 0 = Ioo 0 1 := by
  ext r
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact param_range ht
  intro h
  have p := sub_pos.mpr h.2
  have q : log (1-r) < 0 := log_neg p (sub_lt_self _ h.1)
  exact ⟨-log (1-r), neg_pos.mpr q, by simp [param, exp_log p]⟩

private theorem param_inj : InjOn param (Ioi 0) := by
  intro t _ u _ e
  exact neg_injective (exp_injective (sub_right_injective e))

private theorem param_deriv (t : ℝ) (_ : t ∈ Ioi 0) :
    HasDerivWithinAt param (exp (-t)) (Ioi 0) t := by
  have h := (hasDerivAt_id' t).neg.exp
  exact ((h.const_sub 1).congr_deriv (by simp)).hasDerivWithinAt

/-- All the exact expansion coefficients are finite in the original variable.
The Jacobian supplies one of the two exponential factors. -/
theorem magnetic_integral (n : ℕ) :
    IntegrableOn (fun r => (1-r) * meanLog S r ^ n) (Ioo 0 1) ∧
    (∫ r : ℝ in Ioo 0 1, (1-r) * meanLog S r ^ n) = moment S n := by
  have eq : (fun t => |exp (-t)| • ((1-param t) * meanLog S (param t)^n)) =
      fun t => curve S t ^ n * exp (-2*t) := by
    funext t
    rw [abs_of_pos (exp_pos _), smul_eq_mul, curve,
      show 1 - param t = exp (-t) by unfold param; ring,
      show -2*t = -t + -t by ring, exp_add]
    ring
  rw [← param_image,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi param_deriv param_inj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi param_deriv param_inj, eq]
  exact ⟨moment_int S n, rfl⟩

/-- Physical chain contribution to the anomaly at order n+1 in α.
The coupling is an input. See ChainReading for the diagram derivation. -/
def contribution (α : ℝ) (n : ℕ) :=
  α/π * (S.count * α / (3*π))^n * moment S n

/-- An insertion multiplies the photon line by the sum over the possible
internal species. This formula includes all ordered choices. -/
theorem chain_rule (α : ℝ) (n : ℕ) :
    contribution S α n =
      α/π * ∫ r : ℝ in Ioo 0 1, (1-r) *
        (∑ i, α/(3*π) * vpLog (S.d i * transfer r))^n := by
  rw [contribution, mul_assoc, ← (magnetic_integral S n).2, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => ?_)
  have p := count_pos S
  have e (x : ℝ) : S.count * α / (3*π) * (x / S.count) = α / (3*π) * x := by
    field_simp
  rw [← Finset.mul_sum, mul_left_comm, ← mul_pow, meanLog, e]

theorem contribution_pos (hα : 0 < α) (n : ℕ) : 0 < contribution S α n := by
  have h := count_pos S
  have j := moment_pos S n
  unfold contribution
  positivity

theorem vanishing_coupling (n : ℕ) : contribution S 0 n = 0 := by
  simp [contribution]

/-- With no bubbles the normalization is Schwinger's. -/
theorem bare (α : ℝ) : contribution S α 0 = α/(2*π) := by
  rw [contribution, moment_zero, pow_zero]
  ring

/-- With one bubble recover precisely the sum of the already computed
lepton-pair insertions, with no approximation of the loop masses. -/
theorem single_bubble (α : ℝ) :
    contribution S α 1 = (α/π)^2 * ∑ i, lepton (S.d i) := by
  have h (i : Fin S.count) := spectral_log (S.bounds i).1
  have e (i : Fin S.count) : lepton (S.d i) =
      ∫ r : ℝ in Ioo 0 1, (1-r)/3 * vpLog (S.d i * transfer r) := (h i).2
  simp_rw [e]
  rw [chain_rule, ← integral_finsetSum _ (fun i _ => (h i).1),
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => ?_)
  rw [pow_one, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem electron_bubble (α : ℝ) :
    contribution electron α 1 = (α/π)^2 * (119/36 - π^2/3) := by
  rw [single_bubble]
  change (α/π)^2 * (∑ _i : Fin 1, lepton 1) = _
  rw [Fin.sum_univ_one, equal_mass]

end Zitter.BubbleChain
