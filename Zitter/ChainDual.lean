/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainOptimum

/-!
# The sign of an extremal polynomial gives a dual test

Differentiating the weighted absolute integral in every lower degree
direction proves the orthogonality identities. These supply one lower
bound for all kernels that preserve the moment constraints.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Polynomial

variable {p q : ℝ[X]} {g : ℝ → ℝ} {n : ℕ}

/-- Density for a lower bound. Its absolute value agrees with that of
the input density. Its sign is assigned by the trial polynomial. -/
def dual (p : ℝ[X]) (g : ℝ → ℝ) (v : ℝ) :=
  if 0 ≤ p.eval v then |g v| else -|g v|

theorem abs_dual (p : ℝ[X]) (g : ℝ → ℝ) (v : ℝ) :
    |dual p g v| = |g v| := by
  unfold dual
  split <;> simp

theorem dual_int (p : ℝ[X]) (i : IntegrableOn g (Icc 0 1)) :
    IntegrableOn (dual p g) (Icc 0 1) := by
  have s : MeasurableSet {v | 0 ≤ p.eval v} :=
    measurableSet_le measurable_const p.continuous.measurable
  exact Integrable.piecewise s.nullMeasurableSet i.abs.integrableOn i.abs.neg.integrableOn

private theorem point_deriv {P Q G : ℝ} (hp : P ≠ 0) :
    HasDerivAt (fun t : ℝ => |P + t*Q| * |G|)
      (Q * (if 0 ≤ P then |G| else -|G|)) 0 := by
  have a : HasDerivAt (fun t : ℝ => P + t*Q) Q 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const Q).const_add P)
  rcases hp.lt_or_gt with h|h
  · rw [ite_eq_right h.not_ge,mul_neg,← neg_mul]
    apply (a.neg.mul_const |G|).congr_of_eventuallyEq
    filter_upwards [a.continuousAt.eventually (gt_mem_nhds
      (show P + 0*Q < 0 by simpa using h))] with t ht
    rw [abs_of_neg ht,Pi.neg_apply]
  rw [ite_eq_left h.le]
  apply (a.mul_const |G|).congr_of_eventuallyEq
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds
    (show 0 < P + 0*Q by simpa using h))] with t ht
  rw [abs_of_pos ht]

private theorem point_lip (P Q G : ℝ) :
    LipschitzOnWith (Real.nnabs |Q*G|) (fun t : ℝ => |P+t*Q| * |G|) univ := by
  apply LipschitzWith.lipschitzOnWith
  refine LipschitzWith.of_dist_le_mul fun t u => ?_
  simp only [Real.dist_eq,Real.coe_nnabs,abs_abs,← sub_mul,abs_mul]
  have a := abs_norm_sub_norm_le (P+t*Q) (P+u*Q)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,add_sub_add_left_eq_sub,
    ← sub_mul,abs_mul] at a
  exact (mul_le_mul_of_nonneg_right a (abs_nonneg G)).trans_eq (by ring)

variable (i : IntegrableOn g (Icc 0 1))
    (hp : p ≠ 0)
    (least : ∀ r : ℝ[X], r.degree < n →
      variation (fun v => p.eval v * g v) ≤
      variation (fun v => (p + r).eval v * g v))

include i hp in
/-- At any nonzero polynomial, the first variation is integration
against the signed absolute density. Finitely many zeros do not
affect the differentiation under the integral sign. -/
theorem variation_derivative (q : ℝ[X]) :
    HasDerivAt (fun t : ℝ => variation (fun v => (p + C t * q).eval v * g v))
      (∫ v in Icc (0 : ℝ) 1, q.eval v * dual p g v) 0 := by
  let F (t v : ℝ) := |p.eval v + t * q.eval v| * |g v|
  have e (t : ℝ) : F t = fun v => |(p + C t * q).eval v * g v| := by
    ext v
    simp only [F,eval_add,eval_mul,eval_C,abs_mul]
  have m (t : ℝ) : IntegrableOn (F t) (Icc 0 1) := by
    rw [e]
    exact (i.continuousOn_mul (p+C t*q).continuous.continuousOn isCompact_Icc).abs
  simp only [variation,← e]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (bound := fun v => |q.eval v * g v|) univ_mem
    (Eventually.of_forall fun t => (m t).aestronglyMeasurable) (m 0)
    ((dual_int p i).continuousOn_mul q.continuous.continuousOn
      isCompact_Icc).aestronglyMeasurable
    (Eventually.of_forall fun v => point_lip _ _ _)
    (i.continuousOn_mul q.continuous.continuousOn isCompact_Icc).abs ?_).2
  filter_upwards [p.roots.toFinset.finite_toSet.countable.ae_notMem
    (volume.restrict (Icc (0 : ℝ) 1))] with v hv
  exact point_deriv (P := p.eval v) fun b =>
    hv (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr b))

include i hp in
/-- The moment equations with a linear tilt, including a zero tilt. -/
theorem tilted_test (L : ℝ[X] →ₗ[ℝ] ℝ) (t : ℝ)
    (minimum : ∀ r : ℝ[X], r.degree < n →
      variation (fun v => p.eval v * g v) - t * L p ≤
        variation (fun v => (p+r).eval v * g v) - t * L (p+r))
    (dq : q.degree < n) :
    (∫ v in Icc (0 : ℝ) 1, q.eval v * dual p g v) = t * L q := by
  have h : IsLocalMin (fun a : ℝ =>
      variation (fun v => (p + C a * q).eval v * g v) - t * (L p + a * L q)) 0 := by
    refine Eventually.of_forall fun a => ?_
    dsimp only
    rw [map_zero,zero_mul,add_zero,zero_mul,add_zero]
    have d : (C a * q).degree < n := by
      by_cases b : a = 0
      · simp [b]
      rw [degree_mul,degree_C b,zero_add]
      exact dq
    simpa only [map_add,← smul_eq_C_mul,map_smul,smul_eq_mul] using minimum _ d
  have y : HasDerivAt (fun a : ℝ => t * (L p + a * L q)) (t * L q) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (L q)).const_add (L p)).const_mul t)
  exact sub_eq_zero.mp (h.hasDerivAt_eq_zero ((variation_derivative i hp q).sub y))

include i hp least in
/-- Orthogonality of the signed absolute density. The derivative at
the finitely many roots is immaterial to the integrated derivative. -/
theorem dual_test (dq : q.degree < n) :
    (∫ v in Icc (0 : ℝ) 1, q.eval v * dual p g v) = 0 := by
  have a := tilted_test i hp (0 : ℝ[X] →ₗ[ℝ] ℝ) 0
    (n := n) (by simpa only [zero_mul,sub_zero] using least) dq
  rwa [zero_mul] at a

include i hp least in
theorem dual_moments (k : ℕ) (hk : k < n) :
    (∫ v in Icc (0 : ℝ) 1, dual p g v * v^k) = 0 := by
  simpa only [eval_pow,eval_X,mul_comm] using
    dual_test i hp least (q := X^k) (by simpa using hk)

end Cut

end Zitter.BubbleChain
