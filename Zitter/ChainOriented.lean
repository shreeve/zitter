/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainTilt

/-!
# Orientation and nodes of the tilted optimum

Matching the moment vector to a fraction of the original one keeps
all n + 1 roots on the cut. The orientation on the opposite axis is
essential for using a common pair of signals at all momenta.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Recovery

variable {p q : ℝ[X]} {W : ℝ → ℝ} {n : ℕ} {t : ℝ}

private theorem same_side (p q : ℝ[X]) (W : ℝ → ℝ) (v a : ℝ) (ha : 0 ≤ a) :
    0 ≤ (q.eval v + a * p.eval v) * (Cut.dual q W v + Cut.dual p W v) := by
  simp only [Cut.dual]
  split_ifs with b c c
  · exact mul_nonneg (add_nonneg b (mul_nonneg ha c)) (by positivity)
  · rw [add_neg_cancel,mul_zero]
  · rw [neg_add_cancel,mul_zero]
  exact mul_nonneg_of_nonpos_of_nonpos
    (add_nonpos (le_of_not_ge b) (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge c)))
    (add_nonpos (neg_nonpos.mpr (abs_nonneg _)) (neg_nonpos.mpr (abs_nonneg _)))

private theorem quotient (d : p.degree = n) (l : (q + X * p).natDegree ≤ n)
    (y a : ℝ) (e : q.eval y + a * p.eval y = 0) :
    ∃ u : ℝ[X], u.degree < n ∧
      ∀ v, (v-y) * (u-p).eval v = q.eval v + a * p.eval v := by
  let r := q + X * p + C (a-y)*p
  have b : r.IsRoot y := by
    simp only [r,IsRoot,eval_add,eval_mul,eval_X,eval_C]
    linear_combination e
  obtain ⟨u,g⟩ := dvd_iff_isRoot.mpr b
  have h : r.natDegree ≤ n := (natDegree_add_le ..).trans <|
    max_le l ((natDegree_C_mul_le ..).trans (natDegree_le_of_degree_le d.le))
  refine ⟨u,?_,fun v => ?_⟩
  · by_cases z : u = 0
    · simp [z]
    rw [g,natDegree_mul (X_sub_C_ne_zero _) z,natDegree_X_sub_C] at h
    exact (natDegree_lt_iff_degree_lt z).mp (by omega)
  have w := congrArg (Polynomial.eval v) g
  simp only [r,eval_add,eval_mul,eval_sub,eval_X,eval_C] at w
  rw [eval_sub]
  linear_combination -w

/-- The proper orientation follows from positivity of the extremal
signals where their signs agree, without an assumption on root order. -/
theorem tilted_exterior (i : IntegrableOn W (Icc 0 1))
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (d : p.degree = n) (pos : ∀ y ≤ 0, 0 < p.eval y)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0)
    (ht : 0 ≤ t) (l : (q + X * p).natDegree ≤ n)
    (matchEq : ∀ r : ℝ[X], r.natDegree ≤ n →
      readout r.eval (Cut.dual q W) = t * readout r.eval (Cut.dual p W)) :
    ∀ y ≤ 0, 0 < q.eval y := by
  intro y hy
  by_contra! b
  let a := -q.eval y / p.eval y
  have ha := div_nonneg (neg_nonneg.mpr b) (pos y hy).le
  have c : q.eval y + a * p.eval y = 0 := by
    unfold a
    rw [div_mul_cancel₀ _ (pos y hy).ne',add_neg_cancel]
  obtain ⟨u,du,e⟩ := quotient d l y a c
  have j := Cut.dual_int p i
  have k := Cut.dual_int q i
  have iu := j.continuousOn_mul u.continuous.continuousOn isCompact_Icc
  have ip := j.continuousOn_mul p.continuous.continuousOn isCompact_Icc
  have h : readout (u-p).eval (Cut.dual p W) = -radius p.eval W := by
    simp only [readout,eval_sub,sub_mul]
    rw [integral_sub iu ip,Cut.test_low j z u du,zero_sub]
    exact congrArg Neg.neg (dual_area p W)
  have w : 0 ≤ readout (u-p).eval (Cut.dual q W) + readout (u-p).eval (Cut.dual p W) := by
    unfold readout
    rw [← integral_add (k.continuousOn_mul (u-p).continuous.continuousOn isCompact_Icc)
      (j.continuousOn_mul (u-p).continuous.continuousOn isCompact_Icc)]
    apply integral_nonneg_of_ae
    filter_upwards [Cut.interior_ae] with v hv
    change 0 ≤ (u-p).eval v * Cut.dual q W v + (u-p).eval v * Cut.dual p W v
    rw [← mul_add]
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (hy.trans_lt hv.1))
    rw [← mul_assoc,e]
    exact same_side p q W v a ha
  have deg : (u-p).natDegree ≤ n := (natDegree_sub_le ..).trans
    (max_le (natDegree_le_of_degree_le du.le) (natDegree_le_of_degree_le d.le))
  rw [matchEq _ deg,h] at w
  have r := area_pos i nz (p := p) (by intro f; simp [f] at d)
  linarith [mul_nonneg ht r.le]

/-- All the tilted polynomials have the required n + 1 distinct nodes,
including at zero tilt (a completely exact additional moment). -/
theorem tilted_nodes (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (ht : t ∈ Ico (0 : ℝ) 1) (d : q.degree = ↑(n + 1))
    (matchEq : ∀ r : ℝ[X], r.natDegree ≤ n →
      readout r.eval (Cut.dual q W) = t * readout r.eval (Cut.dual p W)) :
    ∃ b : Finset ℝ, b.card = n + 1 ∧ ∀ v ∈ b, v ∈ Ioo (0 : ℝ) (1 / 4) ∧ q.eval v = 0 := by
  let f (v : ℝ) := Cut.dual q W v - t * Cut.dual p W v
  have j : IntegrableOn f (Icc 0 1) := (Cut.dual_int q i).sub ((Cut.dual_int p i).const_mul t)
  have a (v : ℝ) : Cut.dual q f v = f v := by
    have h := mul_le_of_le_one_left (abs_nonneg (W v)) ht.2.le
    have k := mul_nonneg ht.1 (abs_nonneg (W v))
    simp only [Cut.dual,f]
    split_ifs <;> first | apply abs_of_nonneg; linarith | rw [abs_of_nonpos (by linarith)]; ring
  have m : ¬ f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    intro w
    apply nz
    filter_upwards [w] with v hv
    have e := congrArg abs (sub_eq_zero.mp (show Cut.dual q W v - t * Cut.dual p W v = 0 from hv))
    rw [abs_mul,abs_of_nonneg ht.1,Cut.abs_dual,Cut.abs_dual] at e
    change W v = 0
    by_contra y
    exact (mul_lt_of_lt_one_left (abs_pos.mpr y) ht.2).ne e.symm
  refine Cut.interior_nodes j (fun v hv => by simp [f,Cut.dual,s v hv]) m d ?_
  intro k hk
  have w := matchEq (X^k) (by simpa using Nat.le_of_lt_succ hk)
  have c (r : ℝ[X]) := (Cut.dual_int r i).continuousOn_mul
    (X^k : ℝ[X]).continuous.continuousOn isCompact_Icc
  simp_rw [a]
  have eq (v : ℝ) : f v * v^k =
      (X^k : ℝ[X]).eval v * Cut.dual q W v - t * ((X^k : ℝ[X]).eval v * Cut.dual p W v) := by
    simp only [eval_pow,eval_X,f]
    ring
  simp_rw [eq]
  rw [integral_sub (c q) ((c p).const_mul _),integral_const_mul]
  exact sub_eq_zero.mpr w

end Recovery

end Zitter.BubbleChain
