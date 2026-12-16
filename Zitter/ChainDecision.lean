/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainPrecision

/-!
# A common sharp precision threshold

An extra moment with interval error below the threshold strictly
lowers the best possible worst-case error at every momentum and for
the integrated magnetic reading. At or above threshold it cannot
help even a nonlinear algorithm.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Recovery

variable {p : ℝ[X]} {K W : ℝ → ℝ} {n : ℕ} {r τ : ℝ}

/-- Usefulness means a strict reduction of the attained minimax
error for the given envelope and centered moment constraints. -/
def Improves (K W : ℝ → ℝ) (n : ℕ) (τ : ℝ) : Prop :=
  ∃ r t : ℝ, IsLeast {u | ∃ A, Accurate K W n A u} r ∧
    IsLeast {u | ∃ B, WithMoment K W n τ B u} t ∧ t < r

private theorem same_value (a : IsLeast {u | ∃ A, Accurate K W n A u} r)
    (b : IsLeast {u | ∃ B, WithMoment K W n τ B u} r) : ¬ Improves K W n τ := by
  rintro ⟨s,t,h,k,l⟩
  exact l.ne ((k.unique b).trans (a.unique h))

/-- The same absolute threshold applies to every target. Both sides of
each equivalence concern all algorithms with access to the data. -/
theorem when_useful (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (d : p.degree = n) (h : ∀ y ≤ 0, 0 < p.eval y)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0)
    (ht : 0 ≤ τ) :
    (Improves (Static.kernel 1) W n τ ↔ τ < threshold p W n) ∧
      ∀ x > 0, Improves (spacelike 1 x) W n τ ↔ τ < threshold p W n := by
  have m := natDegree_le_of_degree_le d.le
  obtain ⟨e,a⟩ := static_recovery i s m h z
  rcases lt_or_ge τ (threshold p W n) with lt|ge
  · have pos := threshold_pos i nz d z
    let t := τ / threshold p W n
    have y : t ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg ht pos.le,(div_lt_one pos).mpr lt⟩
    have eq : t * threshold p W n = τ := div_mul_cancel₀ _ pos.ne'
    obtain ⟨q,_,_,_,_,l,b,u⟩ := new_nodes i s nz d h z y
    obtain ⟨_,_,v,w⟩ := calibrated_static i s nz d h z y l b u
    constructor
    · refine iff_of_true ?_ lt
      rw [← eq]
      exact ⟨_,_,a,v,w⟩
    intro x hx
    obtain ⟨_,_,f,g⟩ := calibrated_point i s nz d h z y l b u hx
    refine iff_of_true ?_ lt
    rw [← eq]
    exact ⟨_,_,(point_recovery i s m h z hx).2,f,g⟩
  have j := Cut.dual_int p i
  have k := dual_support s p
  have g := Cut.abs_dual p W
  have c := ignore_optimal (static_upper i m h) j k z g e ge
  refine ⟨iff_of_false (same_value a c) ge.not_gt,fun x hx => ?_⟩
  obtain ⟨v,w⟩ := point_recovery i s m h z hx
  exact iff_of_false (same_value w (ignore_optimal (point_upper i m h hx) j k z g v ge)) ge.not_gt

/-- The information model has both outcomes even with the same data
envelope and order. Exact data improve the optimum. At the positive
threshold additional data leave it unchanged. -/
theorem decision_examples (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0) (n : ℕ) :
    Improves (Static.kernel 1) W n 0 ∧ ∃ τ > 0, ¬ Improves (Static.kernel 1) W n τ := by
  obtain ⟨p,d,h,z⟩ := Cut.exterior i nz n
  have a := threshold_pos i nz d z
  exact ⟨(when_useful i s nz d h z le_rfl).1.mpr a,_,a,
    fun y => (lt_irrefl _) ((when_useful i s nz d h z a.le).1.mp y)⟩

end Recovery

end Zitter.BubbleChain
