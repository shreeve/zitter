/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainTest
import Zitter.ChainPole

/-!
# Quantitative cancellation for high powers of a lepton polarization

The pair threshold restricts the inverse mass coordinate to [0,1 / 4].
A Chebyshev polynomial bounded there can be extremely large at the
point of evaluation outside the cut. All comparisons are exact.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


open Polynomial Chebyshev

variable (S : Species) {α x v : ℝ} {n : ℕ}

/-- The cut vanishes below the lightest allowed pair threshold. -/
theorem spectral_support (α : ℝ) (n : ℕ) (hv : 1 / 4 ≤ v) :
    spectrum S α n v = 0 := by
  have a : combined S α v = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(Cut.pair_ends (S.bounds i).1).2 v (by linarith [(S.bounds i).2]),mul_zero]
  simp [spectrum, Cut.signed, Cut.rim, a]

theorem response_pos (hα : 0 < α) (hx : 0 < x) : 0 < response S α x := by
  have : NeZero S.count := ⟨S.nonempty.ne'⟩
  refine Finset.sum_pos (fun i _ => mul_pos (by positivity) ?_) Finset.univ_nonempty
  have d := mul_pos (S.bounds i).1 hx
  exact vp_at_zero.1 ▸ vpLog_strict (show (0:ℝ) ∈ Ici 0 by simp) d.le d

/-- Price of direct evaluation, measured by the absolute integral
divided by the magnitude of the analytic answer. -/
def condition (α : ℝ) (m : ℕ) (x : ℝ) :=
  (∫ v in Icc (0 : ℝ) 1, |spectrum S α m v / (v + 1/x)|) / |response S α x ^ m|

/-- Chebyshev bound at the spacelike argument. The index is one less
than the number of insertions. -/
def amplification (n : ℕ) (x : ℝ) := (T ℝ n).eval (1+8/x)

theorem amplification_pos (n : ℕ) (hx : 0 < x) : 0 < amplification n x :=
  zero_lt_one.trans_le (one_le_eval_T_real _ (le_add_of_nonneg_right (by positivity)))

/-- Affine change from inverse mass to the Chebyshev interval. -/
def mapped (n : ℕ) := (T ℝ n).comp (1 - C 8 * X)

theorem mapped_degree (n : ℕ) : (mapped n).natDegree ≤ n := by
  rw [mapped, natDegree_comp, natDegree_T, Int.natAbs_natCast]
  apply le_trans (Nat.mul_le_mul_left n (natDegree_sub_le _ _))
  simp

theorem mapped_bound (n : ℕ) (h : v ∈ Icc (0 : ℝ) (1 / 4)) :
    |(mapped n).eval v| ≤ 1 := by
  rw [mapped, eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  apply abs_eval_T_real_le_one
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

theorem mapped_outside (n : ℕ) (x : ℝ) : (mapped n).eval (-1/x) = amplification n x := by
  rw [mapped, eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X, amplification]
  congr 1
  ring

/-- This also applies to another representation with the same support. -/
theorem amplification_bound {g : ℝ → ℝ} (i : IntegrableOn g (Icc 0 1))
    (vanish : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0)
    (sup : ∀ v ≥ 1 / 4, g v = 0) (hx : 0 < x) :
    amplification n x * |∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x)| ≤
      ∫ v in Icc (0 : ℝ) 1, |g v / (v + 1/x)| := by
  have a := Cut.conditioning i hx vanish (mapped_degree n)
    (fun v hv nz => mapped_bound n ⟨hv.1,(lt_of_not_ge (fun e => nz (sup v e))).le⟩)
  rwa [mapped_outside, abs_of_pos (amplification_pos n hx)] at a

/-- The condition number grows at least exponentially with order. -/
theorem condition_lower (hα : 0 < α) (hx : 0 < x) (n : ℕ) :
    amplification n x ≤ condition S α (n+1) x := by
  rw [condition, le_div_iff₀ (abs_pos.mpr (pow_ne_zero _ (response_pos S hα hx).ne')),
    chain_dispersion S α (Nat.succ_pos n) hx]
  exact amplification_bound (spectral_int S α (n+1)) (signed_moments S α n).1
    (fun _ h => spectral_support S α (n+1) h) hx

theorem amplification_four (x : ℝ) :
    amplification 4 x = 8 * (1+8/x)^4 - 8 * (1+8/x)^2 + 1 := by
  rw [amplification, show ((4:ℕ) : ℤ) = 2+2 by norm_num, T_add_two,
    show (2:ℤ)+1 = 1+2 by norm_num, T_add_two,
    show (1:ℤ)+1 = 2 by norm_num, T_two]
  norm_num
  ring

/-- Five insertions at two spacelike momenta in electron units. -/
theorem fifth_condition (hα : 0 < α) :
    51841 ≤ condition S α 5 1 ∧ 3293209612801 ≤ condition S α 5 (1/100) := by
  constructor
  · exact le_trans (by rw [amplification_four]; norm_num)
      (condition_lower S hα (by norm_num : (0:ℝ) < 1) 4)
  exact le_trans (by rw [amplification_four]; norm_num)
      (condition_lower S hα (by norm_num : (0:ℝ) < 1/100) 4)

end Zitter.BubbleChain
