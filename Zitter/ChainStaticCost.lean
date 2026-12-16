/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainStaticBest

/-!
# From a spacelike sign test to the integrated condition number

The reference magnetic contribution is positive. Its ratio of
absolute integral to signed integral has minimum at least one.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Static
open Polynomial


variable {p q : ℝ[X]} {n : ℕ} {g K : ℝ → ℝ} {α : ℝ}

/-- If one normalized polynomial removes cancellation at x = 1,
the polynomial certified by the dual test does so as well. -/
private theorem transfer_sign (i : IntegrableOn g (Icc 0 1))
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0)
    (a : 0 < ∫ v in Icc (0 : ℝ) 1, g v / (v + 1 / (1 : ℝ)))
    (dp : p.natDegree ≤ n) (hp : 0 < p.eval (-1 / 1))
    (l : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p g v * v ^ k) = 0)
    (dq : q.natDegree ≤ n) (eq : q.eval (-1 / 1) = 1)
    (s : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ q.eval v * g v) :
    ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ p.eval v * g v := by
  let f (r : ℝ[X]) (u : ℝ → ℝ) (v : ℝ) := r.eval v * (u v / (v + 1/1))
  have j := Cut.dual_int p i
  have u (r : ℝ[X]) := (Cut.kernel_int i one_pos).continuousOn_mul
    r.continuous.continuousOn isCompact_Icc
  have w (r : ℝ[X]) := (Cut.kernel_int j one_pos).continuousOn_mul
    r.continuous.continuousOn isCompact_Icc
  have b := integral_mono_ae (w q) (u q) (by
    filter_upwards [s,Cut.interior_ae] with v hv hv'
    rw [← mul_div_assoc,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (add_nonneg hv'.1.le (by norm_num))
    refine (le_abs_self _).trans_eq ?_
    rw [← abs_of_nonneg hv, abs_mul, abs_mul, Cut.abs_dual])
  rw [Cut.at_polynomial j one_pos l dq,Cut.at_polynomial i one_pos z dq,
    eq,one_mul,one_mul] at b
  have t := Cut.at_polynomial i one_pos z dp
  have c : variation (f p g) = ∫ v in Icc (0 : ℝ) 1, f p (Cut.dual p g) v := by
    apply integral_congr_ae
    filter_upwards [Cut.interior_ae] with v hv
    have v0 := hv.1
    simp only [f,abs_mul,abs_div,abs_of_pos (by positivity : 0 < v + 1/1),Cut.dual]
    split
    next h => rw [abs_of_nonneg h]
    next h => rw [abs_of_neg (lt_of_not_ge h),neg_div,neg_mul,mul_neg]
  have k : variation (f p g) / |p.eval (-1/1) *
      (∫ v in Icc (0 : ℝ) 1, g v / (v + 1/1))| = 1 := by
    rw [div_eq_one_iff_eq (abs_pos.mpr (mul_pos hp a).ne').ne']
    refine le_antisymm ?_ (by rw [← t]; exact abs_integral_le_integral_abs)
    rw [c,abs_of_pos (mul_pos hp a)]
    exact (Cut.at_polynomial j one_pos l dp).trans_le (mul_le_mul_of_nonneg_left b hp.le)
  filter_upwards [(variation_eq_iff (u p) (mul_pos hp a) t).mp k,Cut.interior_ae]
    with v hv hv'
  have r := hv'.1
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < v + 1/1),zero_mul] at hv
  exact hv

/-- Relative condition number of the single spectral integral giving
the static contribution. -/
def cost (S : Species) (α : ℝ) (n : ℕ) (K : ℝ → ℝ) :=
  variation (fun v => K v * spectrum S α (n+1) v) /
    |∫ v in Icc (0 : ℝ) 1, kernel 1 v * spectrum S α (n+1) v|

variable (S : Species)

private theorem positive (hα : 0 < α) (n : ℕ) :
    0 < ∫ v in Icc (0 : ℝ) 1, kernel 1 v * spectrum S α (n+1) v := by
  have h := contribution_pos S hα (n+1)
  rw [← magnetic] at h
  exact pos_of_mul_pos_right h (by positivity : 0 ≤ α / π)

theorem cost_one_iff (hα : 0 < α) (h : Preserves K n) :
    cost S α n K = 1 ↔
      ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ K v * spectrum S α (n+1) v := by
  obtain ⟨i,e⟩ := h _ (spectral_int S α (n+1))
    (fun _ hv => spectral_support _ _ _ hv.le) (signed_moments S α n).1
  exact variation_eq_iff i (positive S hα n) e

theorem cost_least (hα : 0 < α) (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ (∀ z ≤ 0, 0 < p.eval z) ∧
      Preserves (kernel p) n ∧ 1 ≤ cost S α n (kernel p) ∧
      ∀ K, Preserves K n → cost S α n (kernel p) ≤ cost S α n K := by
  obtain ⟨r,d,l,h,m⟩ := static_best S hα n
  refine ⟨r,natDegree_le_of_degree_le d.le,l,h,?_,
    fun k a => div_le_div_of_nonneg_right (m k a) (abs_nonneg _)⟩
  have e := (h _ (spectral_int S α (n+1)) (fun _ hv => spectral_support _ _ _ hv.le)
    (signed_moments S α n).1).2
  rw [cost,one_le_div (abs_pos.mpr (positive S hα n).ne'),← e]
  exact abs_integral_le_integral_abs

/-- The integrated optimum is one exactly when the phase test can
be passed at a single spacelike point. A competing kernel is required
to preserve only the final integral for each test density. -/
theorem magnetic_iff (hα : 0 < α) (n : ℕ) :
    (∃ K, Preserves K n ∧ cost S α n K = 1) ↔
    (∃ q : ℝ[X], q.natDegree ≤ n ∧ q.eval (-1 / 1) = 1 ∧
      ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1),
        0 ≤ q.eval v * spectrum S α (n+1) v) := by
  constructor
  · rintro ⟨k,h,e⟩
    obtain ⟨q,d,l,u,a,m⟩ := cost_least S hα n
    have z := (cost_one_iff S hα u).mp (((m k h).trans_eq e).antisymm a)
    have b := l (-1 / 1) (by norm_num)
    refine ⟨C (q.eval (-1 / 1))⁻¹ * q,(natDegree_C_mul_le ..).trans d,?_,?_⟩
    · rw [eval_mul,eval_C,inv_mul_cancel₀ b.ne']
    filter_upwards [z,Cut.interior_ae] with v hv t
    rw [eval_mul,eval_C,mul_assoc]
    exact mul_nonneg (inv_pos.mpr b).le ((sign l t.1.le _).mp hv)
  rintro ⟨q,d,e,s⟩
  have i := spectral_int S α (n+1)
  obtain ⟨r,m,b,z⟩ := Cut.exterior i (spectrum_nonzero S hα n) n
  have l := natDegree_le_of_degree_le m.le
  have a := pow_pos (response_pos S hα one_pos) (n+1)
  rw [chain_dispersion S α (Nat.succ_pos n) one_pos] at a
  have t := transfer_sign i (signed_moments S α n).1 a l
    (b (-1/1) (by norm_num)) z d e s
  have h := preserves b l
  refine ⟨_,h,(cost_one_iff S hα h).mpr ?_⟩
  filter_upwards [t,Cut.interior_ae] with v hv hv'
  exact (sign b hv'.1.le _).mpr hv

/-- A single mass admits a cancellation-free static kernel at every order. -/
theorem electron_static (hα : 0 < α) (n : ℕ) :
    ∃ K, Preserves K n ∧ cost electron α n K = 1 := by
  apply (magnetic_iff electron hα n).mpr
  let f := combined electron α
  let q := Cut.align (1/4) (Cut.phase f) n
  have z : 0 < q.eval (-1 / 1) := Cut.align_pos (by norm_num) one_pos _ _
  refine ⟨C (q.eval (-1 / 1))⁻¹ * q,
    (natDegree_C_mul_le ..).trans (Cut.align_degree _ _ n),?_,?_⟩
  · rw [eval_mul,eval_C,inv_mul_cancel₀ z.ne']
  filter_upwards [Cut.interior_ae] with v hv
  have a := (Cut.electron_condition_one hα n one_pos).1 v hv
  change 0 ≤ q.eval v * (spectrum electron α (n+1) v / (v + 1/1)) / q.eval (-1 / 1) at a
  have t := hv.1
  rw [le_div_iff₀ z,zero_mul,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < v + 1/1),
    zero_mul] at a
  rw [eval_mul,eval_C,mul_assoc]
  exact mul_nonneg (inv_pos.mpr z).le a


variable {u w : ℝ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hw : w ∈ Icc (0.000287566 : ℝ) 0.000287604)

/-- Exact power selection for the integrated magnetic observable. -/
theorem magnetic_classification (hα : 0 < α) (n : ℕ) :
    let L := leptons hu hw
    (∃ K, Preserves K n ∧ cost L α n K = 1) ↔ n + 1 ≤ 5 ∨ n + 1 = 11 :=
  (magnetic_iff _ hα n).trans (Mixed.classification hu hw hα one_pos n)

/-- At the other powers, the best static condition is separated
from one by a strictly positive amount for each fixed mass triple. -/
theorem magnetic_strict (hα : 0 < α) (bad : 5 < n + 1) (exc : n + 1 ≠ 11) :
    let L := leptons hu hw
    ∃ c > (1 : ℝ), ∀ K, Preserves K n → c ≤ cost L α n K := by
  obtain ⟨r,_,_,h,b,l⟩ := cost_least (leptons hu hw) hα n
  refine ⟨_,b.lt_of_ne ?_,l⟩
  intro e
  exact ((magnetic_classification hu hw hα n).mp ⟨_,h,e.symm⟩).elim bad.not_ge exc

end Static

end Zitter.BubbleChain
