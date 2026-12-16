/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainAccuracy

/-!
# From one weighted approximation problem to every momentum

Take an extremum of the monic absolute integral against a density.
For any competing multiplier insert a suitable polynomial direction.
A pointwise convex combination compares the two Cauchy integrals.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Polynomial

variable {n : ℕ} {x : ℝ} {p r : ℝ[X]} {g : ℝ → ℝ}

private theorem direction (hp : p.natDegree ≤ n) (hr : r.natDegree ≤ n)
    (e : r.eval (-1 / x) = 1) :
    ∃ d : ℝ[X], d.degree < n ∧ ∀ v,
      (v + 1/x) * d.eval v = p.eval (-1 / x) * r.eval v - p.eval v := by
  have root : (C (p.eval (-1 / x)) * r - p).IsRoot (-1 / x) := by
    rw [IsRoot,eval_sub,eval_mul,eval_C,e,mul_one,sub_self]
  obtain ⟨d,h⟩ := dvd_iff_isRoot.mpr root
  refine ⟨d,?_,fun v => ?_⟩
  · by_cases z : d = 0
    · simp [z]
    have b := (natDegree_sub_le _ p).trans (max_le
      ((natDegree_C_mul_le (p.eval (-1 / x)) r).trans hr) hp)
    rw [h,natDegree_mul (X_sub_C_ne_zero _) z,natDegree_X_sub_C] at b
    exact (natDegree_lt_iff_degree_lt z).mp (by omega)
  have l := congrArg (Polynomial.eval v) h
  simp only [eval_sub,eval_mul,eval_C,eval_X,neg_div,sub_neg_eq_add] at l
  rw [neg_div]
  exact l.symm

private theorem blend {a v c P R D G : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (h : (v + a) * D = c * R - P) :
    |(P+a*D)*G| ≤ |P*G| - a * |P*(G/(v+a))| + a * |c| * |R*(G/(v+a))| := by
  have m : 0 < v+a := by positivity
  have e : (P+a*D)*G = v * (P*(G/(v+a))) + a*c*(R*(G/(v+a))) := by
    field_simp
    linear_combination a * G * h
  have l : |P*G| = (v+a) * |P*(G/(v+a))| := by
    have k : P*G = (v+a) * (P*(G/(v+a))) := by field_simp
    exact (congrArg (fun t => |t|) k).trans (by rw [abs_mul,abs_of_pos m])
  rw [e,l]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul v,abs_of_nonneg hv,abs_mul (a*c),abs_mul a,abs_of_pos ha]
  exact le_of_eq (by ring)

/-- A monic solution to the unweighted L1 problem dominates every
normalized competitor after division by v + 1/x. No derivatives of
the absolute value and no root location results are needed. -/
theorem transfer (i : IntegrableOn g (Icc 0 1)) (hx : 0 < x)
    (hp : p.natDegree ≤ n)
    (least : ∀ d : ℝ[X], d.degree < n →
      variation (fun v => p.eval v * g v) ≤
        variation (fun v => (p + d).eval v * g v))
    (hr : r.natDegree ≤ n) (e : r.eval (-1 / x) = 1) :
    variation (fun v => p.eval v * (g v / (v + 1/x))) ≤
      |p.eval (-1 / x)| * variation (fun v => r.eval v * (g v / (v + 1/x))) := by
  obtain ⟨d,b,l⟩ := direction hp hr e
  let a := 1/x
  have ha : 0 < a := by unfold a; positivity
  let q := C a * d
  have qd : q.degree < n := by
    unfold q
    rw [degree_mul,degree_C ha.ne',zero_add]
    exact b
  have j := kernel_int i hx
  have A := i.continuousOn_mul (p+q).continuous.continuousOn isCompact_Icc
  have B := i.continuousOn_mul p.continuous.continuousOn isCompact_Icc
  have D := j.continuousOn_mul p.continuous.continuousOn isCompact_Icc
  have R := j.continuousOn_mul r.continuous.continuousOn isCompact_Icc
  have t := (B.abs.sub (D.abs.const_mul a)).add (R.abs.const_mul (a * |p.eval (-1 / x)|))
  have z : variation (fun v => (p + q).eval v * g v) ≤
      variation (fun v => p.eval v * g v) -
      a * variation (fun v => p.eval v * (g v / (v + 1/x))) +
      a * |p.eval (-1 / x)| * variation (fun v => r.eval v * (g v / (v + 1/x))) := by
    unfold variation
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_sub' B.abs (D.abs.const_mul a),
      ← integral_add' (B.abs.sub (D.abs.const_mul a))
        (R.abs.const_mul (a * |p.eval (-1 / x)|))]
    apply integral_mono_ae A.abs t
    filter_upwards [interior_ae] with v hv
    simp only [q,eval_add,eval_mul,eval_C,Pi.add_apply,Pi.sub_apply]
    exact blend ha hv.1.le (l v)
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc]
  linarith [least q qd]

end Cut

end Zitter.BubbleChain
