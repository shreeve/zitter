/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainLevels

/-!
# Continuity of the real boundary value through a mass threshold

Instead of differentiating a square root at its endpoint, split at
the subtraction point and rescale the left and the right intervals
to unit length. A single inverse square root dominates both pieces.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {v d : ℝ}

private def portion (d : ℝ) (s : ℝ → ℝ) (v t : ℝ) :=
  (pair d (s v*t+v) - pair d v) / t

private theorem portion_area (s : ℝ → ℝ) (h : s v ≠ 0) :
    (∫ t in Icc (0 : ℝ) 1, portion d s v t) =
      ∫ u in v..s v+v, quotient d v u := by
  have a (t : ℝ) : portion d s v t = s v * quotient d v (s v*t+v) := by
    rw [portion,quotient,add_sub_cancel_right,div_mul_eq_div_div,
      mul_div_assoc',mul_div_cancel₀ _ h]
  simp_rw [a]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add (quotient d v) h v,
    mul_zero,zero_add,mul_one,smul_eq_mul,mul_inv_cancel_left₀ h]

private theorem portion_cont (s : ℝ → ℝ) (c : Continuous s) (hd : 0 < d)
    (b : ∀ u ∈ Ioo (0 : ℝ) 1, |s u| ≤ 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ s u * t + u) (hv : v ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun u => ∫ t in Icc (0 : ℝ) 1, portion d s u t) v := by
  have a := (root_bound (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)).1.const_mul (2*√(4/d))
  apply continuousAt_of_dominated (F := portion d s) _ _ a
  · exact Eventually.of_forall fun t =>
      (((continuous_pair d).comp (by fun_prop)).sub (continuous_pair d)).div_const t
        |>.continuousAt
  · refine Eventually.of_forall fun u => Measurable.aestronglyMeasurable ?_
    have m := (continuous_pair d).measurable
    unfold portion
    fun_prop
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
  filter_upwards [interior_ae] with t ht
  change ‖portion d s u t‖ ≤ 2*√(4/d)*(√|t-0|)⁻¹
  have p := ht.1
  have z := pair_modulus hd ((b u hu).2 t ht) hu.1.le
  rw [add_sub_cancel_right,abs_mul,abs_of_pos p] at z
  have j := z.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_of_le_one_left p.le (b _ hu).1)) (by positivity))
  rw [portion,Real.norm_eq_abs,abs_div,abs_of_pos p,sub_zero,abs_of_pos p]
  refine (div_le_div_of_nonneg_right j p.le).trans_eq ?_
  have r := Real.sqrt_pos.mpr p
  field_simp
  rw [sq_sqrt p.le]

theorem hilbert_cont (hd : 0 < d) : ContinuousOn (hilbert (pair d)) (Ioo (0 : ℝ) 1) := by
  let L := fun v : ℝ => -v
  let R := fun v : ℝ => 1-v
  let P (s : ℝ → ℝ) (u : ℝ) := ∫ t in Icc (0 : ℝ) 1, portion d s u t
  let F (u : ℝ) := P R u - P L u + pair d u * (log (1-u)-log u)
  have e : EqOn (hilbert (pair d)) F (Ioo 0 1) := by
    intro u hu
    have i := quotient_int hd (Ioo_subset_Icc_self hu)
    have p := (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1.le).mpr
      (i.mono_set (Icc_subset_Icc le_rfl hu.2.le))
    have q := (intervalIntegrable_iff_integrableOn_Icc_of_le hu.2.le).mpr
      (i.mono_set (Icc_subset_Icc hu.1.le le_rfl))
    change (∫ t in Icc (0 : ℝ) 1, quotient d u t) + _ = _
    unfold F P
    rw [portion_area R (sub_pos.mpr hu.2).ne',portion_area L (neg_ne_zero.mpr hu.1.ne'),
      show R u + u = 1 from sub_add_cancel _ _,show L u + u = 0 from neg_add_cancel _,
      intervalIntegral.integral_symm (a := 0) (b := u),sub_neg_eq_add,
      add_comm _ (∫ t in (0:ℝ)..u, quotient d u t),
      intervalIntegral.integral_add_adjacent_intervals p q,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le zero_le_one]
  refine ContinuousOn.congr (f := F) ?_ e
  intro u hu
  have l : ContinuousAt (P L) u := by
    refine portion_cont L (by unfold L; fun_prop) hd (fun t ht => ⟨?_,?_⟩) hu
    · simp [L,abs_of_pos ht.1,ht.2.le]
    intro w hw
    unfold L
    nlinarith [ht.1,hw.2]
  have r : ContinuousAt (P R) u := by
    refine portion_cont R (by unfold R; fun_prop) hd (fun t ht => ⟨?_,?_⟩) hu
    · rw [abs_of_pos (sub_pos.mpr ht.2)]
      linarith [ht.1]
    intro w hw
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) hw.1.le) ht.1.le
  exact ((r.sub l).add ((continuous_pair d).continuousAt.mul
    (((((continuousAt_const (y := (1:ℝ))).sub (continuousAt_id' u)).log (sub_pos.mpr hu.2).ne')).sub
      ((continuousAt_id' u).log hu.1.ne')))).continuousWithinAt

end Cut

end Zitter.BubbleChain
