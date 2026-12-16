/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainPhase

/-!
# Align every sign of a spectral jump

Each zero of the second Chebyshev polynomial selects a level of the
phase cosine. Mark the last point at or above that level, with endpoint
conventions for missing levels. The resulting polynomial reproduces
the sign changes without requiring strict monotonicity, root finding
assumptions or differentiability.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Polynomial Chebyshev

variable {y : ℝ → ℝ} {a x v : ℝ}

/-- Upper cut in the phase coordinate, with zero as default. -/
def crossing (a : ℝ) (y : ℝ → ℝ) (c : ℝ) :=
  sSup (insert 0 {t ∈ Ioo (0 : ℝ) a | c ≤ y t})

theorem crossing_bounds (ha : 0 ≤ a) (y : ℝ → ℝ) (c : ℝ) :
    crossing a y c ∈ Icc (0 : ℝ) a := by
  have ub : ∀ t ∈ insert (0:ℝ) {t ∈ Ioo (0 : ℝ) a | c ≤ y t}, t ≤ a := by
    rintro _ (rfl|h)
    · exact ha
    exact h.1.2.le
  exact ⟨le_csSup ⟨_,ub⟩ (mem_insert _ _),csSup_le (insert_nonempty _ _) ub⟩

theorem crossing_sign_at (c : ℝ)
    (o : ∀ t ∈ Ioo 0 a, ∀ u ∈ Ioo 0 a, t < u → c ≤ y u → c ≤ y t)
    (hv : v ∈ Ioo (0 : ℝ) a) :
    0 ≤ (crossing a y c - v) * (y v - c) := by
  by_cases e : c ≤ y v
  · refine mul_nonneg (sub_nonneg.mpr (le_csSup ⟨a,?_⟩ (Or.inr ⟨hv,e⟩))) (sub_nonneg.mpr e)
    rintro _ (rfl|h)
    · exact (hv.1.trans hv.2).le
    exact h.1.2.le
  refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ?_) (sub_nonpos.mpr (le_of_not_ge e))
  refine csSup_le (insert_nonempty _ _) ?_
  rintro t (rfl|h)
  · exact hv.1.le
  exact le_of_not_gt fun m => e (o v hv t h.1 m h.2)

/-- The n simple levels of the second Chebyshev polynomial. -/
def levels (n : ℕ) :=
  (Finset.range n).image (fun k : ℕ => Real.cos ((k+1)*π/(n+1)))

theorem level_count (n : ℕ) : (levels n).card = n := by
  rw [levels,Finset.card_image_of_injOn,Finset.card_range]
  exact (Finset.range n).nodup_map_iff_injOn.mp (roots_U_real_nodup n)

theorem level_product (n : ℕ) (t : ℝ) :
    (U ℝ n).eval t = 2^n * ∏ c ∈ levels n, (t-c) := by
  have e : (U ℝ n).roots = (levels n).val := roots_U_real n
  have z := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := U ℝ n)
    (by rw [e,Finset.card_val,level_count,natDegree_U_natCast])
  rw [e,leadingCoeff_U_natCast] at z
  have p : C ((2:ℝ)^n) * ∏ c ∈ levels n, (X-C c) = U ℝ n := z
  rw [← p,eval_mul,eval_C,eval_prod]
  simp

/-- The polynomial is positive at the spacelike pole to the left of the support. -/
def align (a : ℝ) (y : ℝ → ℝ) (n : ℕ) :=
  ∏ c ∈ levels n, (C (crossing a y c) - X)

theorem align_degree (a : ℝ) (y : ℝ → ℝ) (n : ℕ) : (align a y n).natDegree ≤ n := by
  refine (natDegree_prod_le ..).trans ?_
  calc
    _ ≤ ∑ _c ∈ levels n, (1:ℕ) := by
      refine Finset.sum_le_sum fun c _ => (natDegree_sub_le _ _).trans ?_
      simp
    _ = n := by simp [level_count]

theorem align_eval (a : ℝ) (y : ℝ → ℝ) (n : ℕ) (v : ℝ) :
    (align a y n).eval v = ∏ c ∈ levels n, (crossing a y c - v) := by
  simp [align,eval_prod]

theorem align_pos (ha : 0 ≤ a) (hx : 0 < x) (y : ℝ → ℝ) (n : ℕ) :
    0 < (align a y n).eval (-1/x) := by
  rw [align_eval]
  refine Finset.prod_pos fun c _ => sub_pos.mpr ?_
  exact lt_of_lt_of_le (div_neg_of_neg_of_pos (by norm_num) hx) (crossing_bounds ha y c).1

theorem align_sign_at (n : ℕ)
    (o : ∀ c ∈ levels n, ∀ t ∈ Ioo 0 a, ∀ u ∈ Ioo 0 a, t < u → c ≤ y u → c ≤ y t)
    (hv : v ∈ Ioo (0 : ℝ) a) :
    0 ≤ (align a y n).eval v * (U ℝ n).eval (y v) := by
  rw [align_eval,level_product,mul_left_comm,← Finset.prod_mul_distrib]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun c hc => crossing_sign_at c (o c hc) hv)

theorem align_sign (o : AntitoneOn y (Ioo 0 a)) (hv : v ∈ Ioo (0 : ℝ) a) (n : ℕ) :
    0 ≤ (align a y n).eval v * (U ℝ n).eval (y v) :=
  align_sign_at n (fun _ _ _ ht _ hu l w => w.trans (o ht hu l.le)) hv

end Cut

end Zitter.BubbleChain
