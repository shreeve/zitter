/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainCancellation

/-!
# Inverse-moment sum rules for the signed chain spectrum

These identities hold for any integrable density representing the same
subtracted response, so changing the dispersion construction cannot
restore positivity. They also give normalization and sign tests that
can be applied before numerical integration of the magnetic kernel.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


variable (S : Species) {α : ℝ} {n : ℕ}

/-- The leading small-momentum coefficient for one insertion. -/
def slope (α : ℝ) := α/(15*π) * ∑ i, S.d i

theorem slope_pos (hα : 0 < α) : 0 < slope S α := by
  have : NeZero S.count := ⟨S.nonempty.ne'⟩
  exact mul_pos (by positivity)
    (Finset.sum_pos (fun i _ => (S.bounds i).1) Finset.univ_nonempty)

theorem combined_area (α : ℝ) : (∫ u in Icc (0 : ℝ) 1, combined S α u) = slope S α := by
  have i (j : Fin S.count) :=
    ((Cut.continuous_pair (S.d j)).continuousOn.integrableOn_Icc
      (μ := volume) (a := 0) (b := 1)).const_mul (α/(3*π))
  unfold combined
  rw [integral_finsetSum _ (fun j _ => i j), slope, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, Cut.pair_area (S.bounds j)]
  ring

/-- Universal inverse moments, for any integrable density meeting
the equality at every positive spacelike momentum. -/
theorem inverse_rules {g : ℝ → ℝ} (i : IntegrableOn g (Icc 0 1))
    (spec : ∀ x > 0, response S α x ^ (n + 1) =
      ∫ v in Icc (0 : ℝ) 1, g v / (v + 1 / x)) :
    (∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v^k) = 0) ∧
    (∫ v in Icc (0 : ℝ) 1, g v * v ^ n) = (-1) ^ n * slope S α ^ (n + 1) := by
  rw [← combined_area]
  exact Cut.cancellations (combined_cont S α).continuousOn.integrableOn_Icc i
    (fun x hx => by rw [linear_dispersion S α hx]; exact spec _ hx)

/-- The constructed signed weights realize the full sequence of cancellations. -/
theorem signed_moments (α : ℝ) (n : ℕ) :
    let g := spectrum S α (n+1)
    (∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v^k) = 0) ∧
    (∫ v in Icc (0 : ℝ) 1, g v * v ^ n) = (-1) ^ n * slope S α ^ (n + 1) :=
  inverse_rules S (spectral_int S α (n+1)) (fun _ => chain_dispersion S α (Nat.succ_pos n))

/-- At power two and higher neither sign suffices, even up to null sets.
Cancellation is necessary for every representation in this class. -/
theorem both_signs (hα : 0 < α) (hn : 0 < n)
    {g : ℝ → ℝ} (i : IntegrableOn g (Icc 0 1))
    (spec : ∀ x > 0, response S α x ^ (n + 1) =
      ∫ v in Icc (0 : ℝ) 1, g v / (v + 1 / x)) :
    ¬ (0 ≤ᵐ[volume.restrict (Icc 0 1)] g) ∧ ¬ (g ≤ᵐ[volume.restrict (Icc 0 1)] 0) := by
  have a := inverse_rules S i spec
  have b : (∫ v in Icc (0 : ℝ) 1, g v) = 0 := by simpa using a.1 0 hn
  have c : ¬ g =ᵐ[volume.restrict (Icc 0 1)] 0 := by
    intro e
    have q : (∫ v in Icc (0:ℝ) 1, g v * v ^ n) = 0 := by
      refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [e] with v hv
      simp [hv]
    have p := slope_pos S hα
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))
      (pow_ne_zero (n+1) p.ne')) (a.2.symm.trans q)
  refine ⟨fun j => c ((integral_eq_zero_iff_of_nonneg_ae j i).mp b),?_⟩
  intro j
  apply c
  have h : 0 ≤ᵐ[volume.restrict (Icc 0 1)] -g := by
    filter_upwards [j] with v hv
    exact neg_nonneg.mpr hv
  have e := (integral_eq_zero_iff_of_nonneg_ae h i.neg).mp (by
    change (∫ x in Icc (0 : ℝ) 1, -g x) = 0
    rw [integral_neg,b,neg_zero])
  filter_upwards [e] with v hv
  exact neg_eq_zero.mp hv

end Zitter.BubbleChain
