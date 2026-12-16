/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainData

/-!
# A tilted polynomial for a measurement of finite precision

Write h_p = sign(p) |W| for the extremal signal using n moments.
At fraction t of its additional moment we construct a degree n+1
polynomial q with the first n+1 moments of h_q equal to those of
t h_p. The same q will be used at every momentum.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Recovery

variable {p q : ℝ[X]} {W : ℝ → ℝ} {n : ℕ} {t : ℝ}

private def target (i : IntegrableOn W (Icc 0 1)) (p : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun r := readout r.eval (Cut.dual p W)
  map_add' r s := by
    have j := Cut.dual_int p i
    simp only [readout,eval_add,add_mul]
    exact integral_add (j.continuousOn_mul r.continuous.continuousOn isCompact_Icc)
      (j.continuousOn_mul s.continuous.continuousOn isCompact_Icc)
  map_smul' a r := by
    simp only [readout,eval_smul,smul_eq_mul,mul_assoc,integral_const_mul,RingHom.id_apply]

private theorem target_bound (i : IntegrableOn W (Icc 0 1)) (p r : ℝ[X]) :
    |target i p r| ≤ variation (fun v => r.eval v * W v) := by
  refine abs_integral_le_integral_abs.trans_eq ?_
  apply integral_congr_ae
  filter_upwards with v
  rw [abs_mul,Cut.abs_dual,abs_mul]

theorem dual_area (p : ℝ[X]) (W : ℝ → ℝ) :
    readout p.eval (Cut.dual p W) = radius p.eval W := by
  apply integral_congr_ae
  filter_upwards with v
  rw [abs_mul,Cut.dual]
  split
  next b => rw [abs_of_nonneg b]
  next b => rw [abs_of_neg (lt_of_not_ge b),neg_mul,mul_neg]

theorem area_pos (i : IntegrableOn W (Icc 0 1))
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (hp : p ≠ 0) : 0 < radius p.eval W := by
  have a : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun v => |p.eval v * W v| :=
    Eventually.of_forall fun v => abs_nonneg _
  have j := (i.continuousOn_mul p.continuous.continuousOn isCompact_Icc).abs
  apply lt_of_le_of_ne (integral_nonneg_of_ae a)
  intro e
  have t := (integral_eq_zero_iff_of_nonneg_ae a j).mp e.symm
  apply nz
  filter_upwards [t,p.roots.toFinset.finite_toSet.countable.ae_notMem
    (volume.restrict (Icc (0 : ℝ) 1))] with v hv hn
  exact (mul_eq_zero.mp (abs_eq_zero.mp hv)).resolve_left
    (fun b => hn (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr b)))

/-- The absolute value of the next moment of the extremal signal.
This is also the weighted L1 norm divided by the absolute leading
coefficient, independent of the orientation and normalization of p. -/
def threshold (p : ℝ[X]) (W : ℝ → ℝ) (n : ℕ) :=
  |sample n (Cut.dual p W)|

theorem threshold_eq (i : IntegrableOn W (Icc 0 1)) (d : p.degree = n)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0) :
    |p.leadingCoeff| * threshold p W n = radius p.eval W := by
  have a : 0 ≤ radius p.eval W := integral_nonneg fun _ => abs_nonneg _
  rw [threshold,← abs_mul,sample,← Cut.test_leading (Cut.dual_int p i) z d]
  exact congrArg abs (dual_area p W) |>.trans (abs_of_nonneg a)

theorem threshold_pos (i : IntegrableOn W (Icc 0 1))
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0) (d : p.degree = n)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0) :
    0 < threshold p W n := by
  apply pos_of_mul_pos_right _ (abs_nonneg p.leadingCoeff)
  rw [threshold_eq i d z]
  exact area_pos i nz (by intro a; simp [a] at d)

/-- Interior tilt. The leading term is chosen opposite to that of p.
The optimality equations are valid in every direction through degree n. -/
theorem tilted_polynomial (i : IntegrableOn W (Icc 0 1)) (d : p.degree = n)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ q : ℝ[X], q.degree = ↑(n+1) ∧ (q + X*p).natDegree ≤ n ∧
      ∀ r : ℝ[X], r.natDegree ≤ n →
        readout r.eval (Cut.dual q W) = t * readout r.eval (Cut.dual p W) := by
  let L := target i p
  obtain ⟨u,du,m⟩ := Cut.tilted_minimum i L (target_bound i p) ht (-(X*p)) (n+1)
  let q := -(X*p) + u
  have a : (-(X*p)).degree = ↑(n+1) := by
    rw [degree_neg,degree_mul,degree_X,d,add_comm,Nat.cast_add,Nat.cast_one]
  have b : q.degree = ↑(n+1) := by
    unfold q
    rw [degree_add_eq_left_of_degree_lt (du.trans_eq a.symm),a]
  have c : q ≠ 0 := by intro l; rw [l,degree_zero] at b; exact WithBot.bot_ne_coe b
  refine ⟨q,b,?_,fun r hr => Cut.tilted_test i c L t m ?_⟩
  · rw [show q + X*p = u by unfold q; abel]
    by_cases k : u = 0
    · simp [k]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt k).mpr du)
  exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hr)
    (by exact_mod_cast Nat.lt_succ_self n)

end Recovery

end Zitter.BubbleChain
