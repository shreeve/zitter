/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainRobust

/-!
# The information gain from additional exact moments

Multiplying the existing optimal polynomial by a shifted Chebyshev
polynomial gives a guaranteed improvement for any fixed error envelope.
The comparison is with the best possible recovery before the new data,
even allowing nonlinear algorithms.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Recovery

open Chebyshev
variable {p : ℝ[X]} {W : ℝ → ℝ} {x r t : ℝ} {n k : ℕ}

private theorem exterior_mapped (k : ℕ) (z : ℝ) (hz : z ≤ 0) :
    0 < (mapped k).eval z := by
  rw [mapped,eval_comp,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  exact zero_lt_one.trans_le (one_le_eval_T_real _ (by linarith))

private theorem improve (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (h : ∀ z ≤ 0, 0 < p.eval z) (k : ℕ) (hx : 0 < x) :
    amplification k x * radius (spacelike (mapped k * p) x) W ≤
      radius (spacelike p x) W := by
  rw [radius,radius,variation,variation,← integral_const_mul]
  apply integral_mono_ae ((point_int _ hx i).abs.const_mul _) (point_int _ hx i).abs
  filter_upwards [Cut.interior_ae] with v hv
  change amplification k x * |spacelike (mapped k * p) x v * W v| ≤ |spacelike p x v * W v|
  by_cases b : 1 / 4 ≤ v
  · simp [s v b]
  have m := amplification_pos k hx
  have l := h (-1/x) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have a : amplification k x * (spacelike (mapped k * p) x v * W v) =
      (mapped k).eval v * (spacelike p x v * W v) := by
    have c := hv.1
    rw [spacelike,spacelike,eval_mul,eval_mul,mapped_outside]
    field_simp
  rw [← abs_of_pos m,← abs_mul,a,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mapped_bound _ ⟨hv.1.le,(lt_of_not_ge b).le⟩)

/-- If r and t are the best possible worst-case errors with n and n+k
known moments, the ratio is controlled by a Chebyshev value depending
only on k and x. The noise envelope is identical in the two problems. -/
theorem extra_moments (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0) (hx : 0 < x)
    (a : IsLeast {u | ∃ A, Accurate (spacelike 1 x) W n A u} r)
    (b : IsLeast {u | ∃ A, Accurate (spacelike 1 x) W (n+k) A u} t) :
    amplification k x * t ≤ r := by
  obtain ⟨p,d,h,z⟩ := Cut.exterior i nz n
  have m := natDegree_le_of_degree_le d.le
  have e := (point_recovery i s m h z hx).2
  have j : (mapped k * p).natDegree ≤ n+k :=
    (natDegree_mul_le ..).trans ((Nat.add_le_add (mapped_degree k) m).trans_eq (Nat.add_comm k n))
  have y (u : ℝ) (hu : u ≤ 0) : 0 < (mapped k * p).eval u := by
    rw [eval_mul]
    exact mul_pos (exterior_mapped k u hu) (h u hu)
  have c := b.2 (show radius (spacelike (mapped k * p) x) W ∈
    {u | ∃ A, Accurate (spacelike 1 x) W (n+k) A u} from ⟨_,point_upper i j y hx⟩)
  rw [a.unique e]
  exact (mul_le_mul_of_nonneg_left c (amplification_pos k hx).le).trans (improve i s h k hx)

/-- One additional exact moment reduces the absolute minimax error
at x=1/100 by a factor of at least 801. -/
theorem one_more (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (a : IsLeast {u | ∃ A, Accurate (spacelike 1 (1/100)) W n A u} r)
    (b : IsLeast {u | ∃ A, Accurate (spacelike 1 (1/100)) W (n+1) A u} t) :
    801 * t ≤ r := by
  have c := extra_moments i s nz (by norm_num : 0 < (1:ℝ)/100) a b
  norm_num [amplification,T_one] at c
  exact c

end Recovery

end Zitter.BubbleChain
