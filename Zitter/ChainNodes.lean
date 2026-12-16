/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainStaticCost

/-!
# Distinct interior nodes of an optimal weight

A nonzero signed density supported on the pair interval has n vanishing
moments. A degree n polynomial with the same sign must have n distinct
interior roots. The density can vanish on large parts of the interval.
This guarantees the node representation used by the numerical algorithm.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Cut

variable {p q : ℝ[X]} {g : ℝ → ℝ} {n : ℕ}

/-- The zero moments annihilate every polynomial of degree below n. -/
theorem test_low (i : IntegrableOn g (Icc 0 1))
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0)
    (q : ℝ[X]) (d : q.degree < n) :
    (∫ v in Icc (0 : ℝ) 1, q.eval v * g v) = 0 := by
  by_cases h : q = 0
  · simp [h]
  have u (k : ℕ) : IntegrableOn (fun v => g v * v ^ k) (Icc 0 1) :=
    i.mul_continuousOn (continuous_id.pow k).continuousOn isCompact_Icc
  have e (v : ℝ) : q.eval v * g v =
      ∑ k ∈ Finset.range (q.natDegree+1), q.coeff k * (g v * v^k) := by
    rw [eval_eq_sum_range,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun k _ => (u k).const_mul (q.coeff k))]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [integral_const_mul,z k ((Finset.mem_range_succ_iff.mp hk).trans_lt
    ((natDegree_lt_iff_degree_lt h).mpr d)),mul_zero]

/-- Only the leading coefficient survives against a density with
exactly the first n moments constrained to zero. -/
theorem test_leading (i : IntegrableOn g (Icc 0 1))
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0)
    (d : p.degree = n) :
    (∫ v in Icc (0 : ℝ) 1, p.eval v * g v) =
      p.leadingCoeff * (∫ v in Icc (0 : ℝ) 1, g v * v ^ n) := by
  have hp : p ≠ 0 := by intro b; simp [b] at d
  have e := test_low i z p.eraseLead ((degree_eraseLead_lt hp).trans_eq d)
  have j : IntegrableOn (fun v => g v * v ^ n) (Icc 0 1) :=
    i.mul_continuousOn (continuous_id.pow _).continuousOn isCompact_Icc
  have m (v : ℝ) : p.eval v * g v =
      p.eraseLead.eval v * g v + p.leadingCoeff * (g v * v ^ n) := by
    have q := congrArg (Polynomial.eval v) p.eraseLead_add_C_mul_X_pow
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,natDegree_eq_of_degree_eq_some d] at q
    rw [← q]
    ring
  simp_rw [m]
  rw [integral_add (i.continuousOn_mul p.eraseLead.continuous.continuousOn isCompact_Icc)
    (j.const_mul _),e,zero_add,integral_const_mul]

private theorem many_signs (i : IntegrableOn g (Icc 0 1))
    (s : ∀ v ≥ 1 / 4, g v = 0)
    (nz : ¬ g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (z : ∀ r : ℝ[X], r.degree < n → (∫ v in Icc (0 : ℝ) 1, r.eval v * g v) = 0)
    (h : ∀ v, 0 ≤ p.eval v * g v)
    (hp : p ≠ 0) (hq : q ≠ 0) (d : q.degree < n) :
    ∃ v ∈ Ioo (0 : ℝ) (1/4), p.eval v * q.eval v < 0 := by
  by_contra! none
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have a : 0 ≤ᵐ[μ] fun v => q.eval v * g v := by
    filter_upwards [interior_ae,p.roots.toFinset.finite_toSet.countable.ae_notMem μ]
      with v hv hn
    change 0 ≤ q.eval v * g v
    rcases lt_or_ge v (1/4) with l|l
    · have m : p.eval v ≠ 0 := fun e => hn (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e))
      apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero m)
      have w := mul_nonneg (none v ⟨hv.1,l⟩) (h v)
      convert w using 1
      ring
    rw [s v l,mul_zero]
  have j := i.continuousOn_mul q.continuous.continuousOn isCompact_Icc
  have t := (integral_eq_zero_iff_of_nonneg_ae a j).mp (z q d)
  apply nz
  filter_upwards [t,q.roots.toFinset.finite_toSet.countable.ae_notMem μ] with v hv hn
  exact (mul_eq_zero.mp hv).resolve_left fun b => hn
    (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr b))

private theorem remove_root {u : ℝ} (d : p.natDegree = n + 1) (e : p.eval u = 0) :
    ∃ q : ℝ[X], p = (X - C u) * q ∧ q ≠ 0 ∧ q.natDegree = n := by
  obtain ⟨q,m⟩ := dvd_iff_isRoot.mpr (show p.IsRoot u from e)
  have b : q ≠ 0 := by
    intro a
    simp [m,a] at d
  rw [m,natDegree_mul (X_sub_C_ne_zero _) b,natDegree_X_sub_C] at d
  exact ⟨q,m,b,by omega⟩

private theorem roots_from_sign (i : IntegrableOn g (Icc 0 1))
    (s : ∀ v ≥ 1 / 4, g v = 0)
    (nz : ¬ g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (z : ∀ r : ℝ[X], r.degree < n → (∫ v in Icc (0 : ℝ) 1, r.eval v * g v) = 0)
    (h : ∀ v, 0 ≤ p.eval v * g v)
    (hp : p ≠ 0) (d : p.natDegree = n) :
    ∃ b : Finset ℝ, b.card = n ∧ ∀ v ∈ b, v ∈ Ioo (0 : ℝ) (1 / 4) ∧ p.eval v = 0 := by
  induction n generalizing p g with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ n ih =>
    have both {q : ℝ[X]} := many_signs i s nz z h hp (q := q)
    obtain ⟨a,ha,la⟩ := both (q := 1) one_ne_zero
      ((natDegree_lt_iff_degree_lt one_ne_zero).mp (by simp))
    obtain ⟨b,hb,lb⟩ := both (q := -1) (by simp)
      ((natDegree_lt_iff_degree_lt (by simp : (-1 : ℝ[X]) ≠ 0)).mp (by simp))
    simp only [eval_one,mul_one] at la
    simp only [eval_neg,eval_one,mul_neg,mul_one,neg_lt_zero] at lb
    obtain ⟨u,hu,e⟩ := isPreconnected_Ioo.intermediate_value ha hb
      p.continuous.continuousOn (show (0 : ℝ) ∈ Icc (p.eval a) (p.eval b) from ⟨la.le,lb.le⟩)
    obtain ⟨q,m,hq,dq⟩ := remove_root d e
    have single : q.eval u ≠ 0 := by
      intro y
      obtain ⟨l,r⟩ := dvd_iff_isRoot.mpr (show q.IsRoot u from y)
      have hl : l ≠ 0 := by
        intro w
        exact hq (by simp [r,w])
      rw [r,natDegree_mul (X_sub_C_ne_zero _) hl,natDegree_X_sub_C] at dq
      obtain ⟨v,_,t⟩ := both hl ((natDegree_lt_iff_degree_lt hl).mp (by omega))
      simp only [m,r,eval_mul,eval_sub,eval_X,eval_C] at t
      exact t.not_ge (by nlinarith only [sq_nonneg ((v-u)*l.eval v)])
    let f (v : ℝ) := (v-u)*g v
    have j : IntegrableOn f (Icc 0 1) :=
      i.continuousOn_mul (continuous_id.sub continuous_const).continuousOn isCompact_Icc
    have supp (v : ℝ) (hv : 1/4 ≤ v) : f v = 0 := by simp [f,s v hv]
    have nonzero : ¬ f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
      intro a
      apply nz
      filter_upwards [a,(Set.countable_singleton u).ae_notMem
        (volume.restrict (Icc (0 : ℝ) 1))] with v hv hn
      exact (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hn)
    have test (r : ℝ[X]) (hr : r.degree < n) :
        (∫ v in Icc (0 : ℝ) 1, r.eval v * f v) = 0 := by
      by_cases c : r = 0
      · simp [c]
      have k := (natDegree_lt_iff_degree_lt c).mpr hr
      have l := z (r * (X - C u)) ((natDegree_lt_iff_degree_lt
        (mul_ne_zero c (X_sub_C_ne_zero u))).mp (by
          rw [natDegree_mul c (X_sub_C_ne_zero u),natDegree_X_sub_C]
          omega))
      simpa only [f,eval_mul,eval_sub,eval_X,eval_C,mul_assoc] using l
    have sign (v : ℝ) : 0 ≤ q.eval v * f v := by
      simpa only [f,m,eval_mul,eval_sub,eval_X,eval_C,mul_assoc,mul_left_comm,mul_comm] using h v
    obtain ⟨t,ct,rt⟩ := ih j supp nonzero test sign hq dq
    have free : u ∉ t := fun w => single (rt u w).2
    refine ⟨insert u t,by rw [Finset.card_insert_of_notMem free,ct],?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|w
    · exact ⟨hu,e⟩
    exact ⟨(rt v w).1,by simp [m,(rt v w).2]⟩

/-- Every polynomial passing the dual moment test at full degree has
a complete set of distinct real zeros strictly inside the pair interval.
The density need not have a fixed sign or full support. -/
theorem interior_nodes (i : IntegrableOn g (Icc 0 1))
    (s : ∀ v ≥ 1 / 4, g v = 0)
    (nz : ¬ g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (d : p.degree = n)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, dual p g v * v ^ k) = 0) :
    ∃ b : Finset ℝ, b.card = n ∧ ∀ v ∈ b, v ∈ Ioo (0 : ℝ) (1 / 4) ∧ p.eval v = 0 := by
  have hp : p ≠ 0 := by
    intro a
    simp [a] at d
  have j := dual_int p i
  refine roots_from_sign j (fun v hv => by simp [dual,s v hv]) ?_ (test_low j z)
    ?_ hp (natDegree_eq_of_degree_eq_some d)
  · intro e
    apply nz
    filter_upwards [e] with v hv
    exact abs_eq_zero.mp ((abs_dual p g v).symm.trans (by rw [hv]; simp))
  intro v
  unfold dual
  split
  next w => exact mul_nonneg w (abs_nonneg _)
  next w => exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge w) (neg_nonpos.mpr (abs_nonneg _))

end Cut

namespace Static

variable {p : ℝ[X]} {n : ℕ} {α : ℝ}

private theorem leading_test (hp : p ≠ 0) :
    (∫ v in Icc (0 : ℝ) 1, p.eval v * spectrum electron 1 (p.natDegree+1) v) ≠ 0 := by
  have i := spectral_int electron 1 (p.natDegree+1)
  obtain ⟨z,t⟩ := signed_moments electron 1 p.natDegree
  rw [Cut.test_leading i z (degree_eq_natDegree hp),t]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (slope_pos electron one_pos).ne'))

/-- A polynomial subtraction of degree below n cannot bias the magnetic
integral. Every nonzero subtraction of higher degree fails for a concrete
test density given by a power of the electron polarization. -/
theorem subtraction_iff :
    Preserves (fun v => kernel 1 v - p.eval v) n ↔ p.degree < n := by
  have diff (g : ℝ → ℝ) (i : IntegrableOn g (Icc 0 1)) :
      IntegrableOn (fun v => (kernel 1 v - p.eval v) * g v) (Icc 0 1) ∧
      (∫ v in Icc (0 : ℝ) 1, (kernel 1 v - p.eval v) * g v) =
        (∫ v in Icc (0 : ℝ) 1, kernel 1 v * g v) -
          ∫ v in Icc (0 : ℝ) 1, p.eval v * g v := by
    have j := (plain i).1
    have l := i.continuousOn_mul p.continuous.continuousOn isCompact_Icc
    simp only [sub_mul]
    exact ⟨j.sub l,integral_sub j l⟩
  constructor
  · intro h
    by_contra a
    have b : p ≠ 0 := by
      intro y
      simp [y] at a
    have d := le_of_not_gt (mt (natDegree_lt_iff_degree_lt b).mp a)
    have i := spectral_int electron 1 (p.natDegree+1)
    have t := (h _ i (fun _ hv => spectral_support _ _ _ hv.le)
      (fun k hk => (signed_moments electron 1 p.natDegree).1 k (hk.trans_le d))).2
    rw [(diff _ i).2,sub_eq_self] at t
    exact leading_test b t
  intro d g i _ z
  exact ⟨(diff _ i).1,(diff _ i).2.trans (by rw [Cut.test_low i z p d,sub_zero])⟩

/-- The interpolation points and their values may be approximate. Only
the degree matters for exactness in real arithmetic. -/
theorem any_samples (b : Finset ℝ) (y : ℝ → ℝ) (k : b.card ≤ n) :
    Preserves (fun v => kernel 1 v - (Lagrange.interpolate b id y).eval v) n :=
  subtraction_iff.mpr ((Lagrange.degree_interpolate_lt y
    (s := b) (v := id) (fun _ _ _ _ a => a)).trans_le (by exact_mod_cast k))

/-- The global optimum over all admissible kernels can be obtained by
sampling the ordinary magnetic kernel at exactly n distinct interior masses. -/
theorem optimal_nodes (S : Species) (hα : 0 < α) (n : ℕ) :
    ∃ b : Finset ℝ, b.card = n ∧ (∀ v ∈ b, v ∈ Ioo (0 : ℝ) (1/4)) ∧
      let L := fun v => kernel 1 v - (Lagrange.interpolate b id (kernel 1)).eval v
      Preserves L n ∧ ∀ K, Preserves K n → cost S α n L ≤ cost S α n K := by
  obtain ⟨p,d,h,z,_,best,_⟩ := simultaneous S hα n
  obtain ⟨b,k,r⟩ := Cut.interior_nodes (spectral_int S α _)
    (fun _ hv => spectral_support S α _ hv) (spectrum_nonzero S hα n) d z
  refine ⟨b,k,fun v hv => (r v hv).1,any_samples _ _ k.le,fun K a => ?_⟩
  have deg : p.natDegree ≤ b.card := (natDegree_eq_of_degree_eq_some d).trans k.symm |>.le
  have eq (v : ℝ) (hv : 0 ≤ v) :=
    interpolation deg h (fun u hu => ⟨(r u hu).1.1.le,(r u hu).2⟩) hv
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) (best K a)) (abs_nonneg _)
  apply integral_congr_ae
  filter_upwards [Cut.interior_ae] with v hv
  rw [eq v hv.1.le]

end Static

end Zitter.BubbleChain
