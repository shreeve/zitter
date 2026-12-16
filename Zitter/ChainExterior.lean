/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainDual

/-!
# An extremal polynomial with a positive exterior

A nonzero input density forces the minimizer to have no roots on
the closed negative half-line. Orient it to be positive there.
The reciprocal is bounded even at the static integration endpoints.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Polynomial

variable {g : ℝ → ℝ} {p : ℝ[X]} {n : ℕ}

private theorem outside (i : IntegrableOn g (Icc 0 1))
    (nz : ¬ g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (d : p.degree = n)
    (orth : ∀ q : ℝ[X], q.degree < n →
      (∫ v in Icc (0 : ℝ) 1, q.eval v * dual p g v) = 0)
    {a : ℝ} (ha : a ≤ 0) : p.eval a ≠ 0 := by
  intro e
  obtain ⟨q,h⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from e)
  have b : q ≠ 0 := by
    intro u
    rw [h,u,mul_zero,degree_zero] at d
    simp at d
  have l : q.degree < n := by
    rw [h,degree_mul,degree_X_sub_C,degree_eq_natDegree b] at d
    rw [← d,degree_eq_natDegree b,add_comm]
    exact_mod_cast Nat.lt_succ_self q.natDegree
  have t := orth q l
  have j := (dual_int p i).continuousOn_mul q.continuous.continuousOn isCompact_Icc
  have pos : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun v => q.eval v * dual p g v := by
    filter_upwards [interior_ae] with v hv
    have r := sub_pos.mpr (ha.trans_lt hv.1)
    simp only [Pi.zero_apply,dual,h,eval_mul,eval_sub,eval_X,eval_C]
    split
    next u => exact mul_nonneg (nonneg_of_mul_nonneg_right u r) (abs_nonneg _)
    next u =>
      apply mul_nonneg_of_nonpos_of_nonpos _ (neg_nonpos.mpr (abs_nonneg _))
      exact le_of_not_gt fun y => u (mul_pos r y).le
  have z := (integral_eq_zero_iff_of_nonneg_ae pos j).mp t
  apply nz
  filter_upwards [z,q.roots.toFinset.finite_toSet.countable.ae_notMem
    (volume.restrict (Icc (0 : ℝ) 1))] with v hv hn
  have r := (mul_eq_zero.mp hv).resolve_left fun y =>
    hn (Multiset.mem_toFinset.mpr ((mem_roots b).mpr y))
  exact abs_eq_zero.mp ((abs_dual p g v).symm.trans (by rw [r,abs_zero]))

/-- An oriented solution with a dual witness for all n constraints. -/
theorem exterior (i : IntegrableOn g (Icc 0 1))
    (nz : ¬ g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0) (n : ℕ) :
    ∃ p : ℝ[X], p.degree = n ∧ (∀ z ≤ 0, 0 < p.eval z) ∧
      ∀ k < n, (∫ v in Icc (0 : ℝ) 1, dual p g v * v^k) = 0 := by
  obtain ⟨q,m,d,b⟩ := least_monic i n
  have e (z : ℝ) (hz : z ≤ 0) := outside i nz d
    (fun _ h => dual_test i m.ne_zero b h) hz
  rcases (e 0 le_rfl).lt_or_gt with l|l
  · refine ⟨-q,by rw [degree_neg,d],?_,?_⟩
    · intro z hz
      rw [eval_neg,neg_pos]
      by_contra! a
      obtain ⟨u,hu,f⟩ := intermediate_value_Icc' hz q.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨l.le,a⟩)
      exact e u hu.2 f
    refine dual_moments i (neg_ne_zero.mpr m.ne_zero) ?_
    intro r hr
    have h := b (-r) (by rw [degree_neg]; exact hr)
    rw [show -q + r = -(q + -r) by abel]
    simpa only [variation,eval_neg,neg_mul,abs_neg] using h
  refine ⟨q,d,?_,dual_moments i m.ne_zero b⟩
  intro z hz
  by_contra! a
  obtain ⟨u,hu,f⟩ := intermediate_value_Icc hz q.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨a,l.le⟩)
  exact e u hu.2 f

/-- Positivity on the closed negative axis gives a uniform lower bound
there for polynomials, unlike a general continuous function. -/
theorem exterior_floor (h : ∀ z ≤ 0, 0 < p.eval z) :
    ∃ b > (0 : ℝ), ∀ z ≤ 0, b ≤ p.eval z := by
  by_cases d : 0 < p.degree
  · obtain ⟨a,ha⟩ := eventually_atBot.1
      ((abs_tendsto_atBot d).eventually (eventually_ge_atTop (1 : ℝ)))
    have ne := left_mem_Icc.mpr (min_le_right a (0 : ℝ))
    obtain ⟨u,hu,g⟩ := isCompact_Icc.exists_isMinOn ⟨_,ne⟩ p.continuous.continuousOn
    refine ⟨min 1 (p.eval u),lt_min one_pos (h u hu.2),fun z hz => ?_⟩
    by_cases y : z ≤ a
    · exact (min_le_left _ _).trans ((ha z y).trans_eq (abs_of_pos (h z hz)))
    exact (min_le_right _ _).trans
      (g (show z ∈ Icc (min a 0) 0 from ⟨(min_le_left _ _).trans (le_of_not_ge y),hz⟩))
  refine ⟨p.eval 0,h 0 le_rfl,fun z _ => ?_⟩
  rw [eq_C_of_degree_le_zero (le_of_not_gt d),eval_C,eval_C]

end Cut

end Zitter.BubbleChain
