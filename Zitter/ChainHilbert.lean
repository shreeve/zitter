/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainAligned
import Zitter.ChainLeptons

/-!
# Real boundary data of a single bubble

Reduce the subtracted integral from [0,1] to the actual support,
including the change in its endpoint logarithm. The value where the
subtraction occurs is immaterial to the integral. A Jacobian identity
will allow a point on the cut or at threshold.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {d v : ℝ}

/-- The subtracted real part, before restoring the endpoint logarithm. -/
def quotient (d v u : ℝ) := (pair d u - pair d v) / (u-v)

theorem quotient_int (hd : 0 < d) (hv : v ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (quotient d v) (Icc 0 1) := by
  refine ((root_bound hv).1.const_mul (2*√(4/d))).mono'
    (((continuous_pair d).measurable.sub measurable_const).div
    (measurable_id'.sub measurable_const)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  change ‖quotient d v u‖ ≤ 2*√(4/d)*(√|u-v|)⁻¹
  by_cases e : u = v
  · simp [e,quotient]
  have p := abs_pos.mpr (sub_ne_zero.mpr e)
  have k := Real.sqrt_pos.mpr p
  rw [quotient,Real.norm_eq_abs,abs_div]
  refine (div_le_div_of_nonneg_right (pair_modulus hd hu.1 hv.1) p.le).trans_eq ?_
  nth_rw 2 [← sq_sqrt p.le]
  field_simp

theorem combined_real (S : Species) (α : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    hilbert (combined S α) v = α/(3*π) * ∑ i, hilbert (pair (S.d i)) v := by
  have e (u : ℝ) : (combined S α u - combined S α v) / (u-v) =
      α/(3*π) * (∑ i, quotient (S.d i) v u) := by
    simp only [combined, ← Finset.sum_sub_distrib, ← mul_sub,
      ← Finset.mul_sum, quotient, ← Finset.sum_div,mul_div_assoc]
  simp only [hilbert,e,integral_const_mul,Finset.sum_add_distrib]
  unfold combined
  rw [integral_finsetSum _ (fun i _ => quotient_int (S.bounds i).1 hv),← Finset.mul_sum,
    ← Finset.sum_mul, mul_add, mul_assoc]
  rfl

theorem support_real (hd : d ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    hilbert (pair d) v =
      (∫ u in Icc (0 : ℝ) (d/4), quotient d v u) + pair d v * (log (d/4-v) - log v) := by
  have p : 0 ≤ d/4 := by linarith [hd.1]
  have r : d/4 ≤ 1 := by linarith [hd.2]
  have i := quotient_int hd.1 (Ioo_subset_Icc_self hv)
  have j := (intervalIntegrable_iff_integrableOn_Icc_of_le p).mpr
    (i.mono_set (Icc_subset_Icc le_rfl r))
  have k := (intervalIntegrable_iff_integrableOn_Icc_of_le r).mpr
    (i.mono_set (Icc_subset_Icc p le_rfl))
  change (∫ u in Icc (0 : ℝ) 1, quotient d v u) + _ = _
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le p,
    ← intervalIntegral.integral_add_adjacent_intervals j k]
  by_cases e : v < d/4
  · have b : (∫ u in d/4..1, quotient d v u) =
        -pair d v * (log (1-v) - log (d/4-v)) := by
      rw [← log_div (sub_pos.mpr hv.2).ne' (sub_pos.mpr e).ne',
        ← integral_one_div_of_pos (sub_pos.mpr e) (sub_pos.mpr hv.2),
        ← intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1/u) v,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le r] at hu
      rw [quotient,(pair_ends hd.1).2 _ hu.1]
      ring
    rw [b]
    ring
  have b : (∫ u in d/4..1, quotient d v u) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro u hu
    rw [uIcc_of_le r] at hu
    simp [quotient,(pair_ends hd.1).2 _ hu.1,(pair_ends hd.1).2 _ (le_of_not_gt e)]
  simp [b,(pair_ends hd.1).2 _ (le_of_not_gt e)]

/-- A change of variables valid also at a singular endpoint. -/
theorem speed_integral (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ u in Icc (0 : ℝ) (d/4), g u) =
      ∫ z in (0:ℝ)..1, d*z/2 * g (d*(1-z^2)/4) := by
  let p (z : ℝ) := d*(1-z^2)/4
  have back (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : speed d (p z) = z := by
    rw [speed,show 1 - 4/d*p z = z^2 by unfold p; field_simp; ring,sqrt_sq hz.1]
  have eq : p '' Icc 0 1 = Icc 0 (d/4) := by
    ext u
    constructor
    · rintro ⟨z,hz,rfl⟩
      unfold p
      have e := pow_le_one₀ hz.1 hz.2 (n := 2)
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left e hd.le, mul_nonneg hd.le (sq_nonneg z)]
    intro hu
    have b : 0 ≤ 1 - 4/d*u := by rw [sub_nonneg]; field_simp; linarith [hu.2]
    refine ⟨speed d u,speed_range hd hu.1,?_⟩
    unfold p speed
    rw [sq_sqrt b]
    field_simp
    ring
  have der (z : ℝ) (_ : z ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt p (-d*z/2) (Icc (0:ℝ) 1) z := by
    apply HasDerivAt.hasDerivWithinAt
    refine (((((hasDerivAt_id' z).fun_pow 2).const_sub 1).const_mul d).div_const 4).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have inj : InjOn p (Icc 0 1) := fun z hz u hu h => by
    rw [← back z hz,h,back u hu]
  rw [← eq,integral_image_eq_integral_abs_deriv_smul measurableSet_Icc der inj,
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  have a := hz.1
  rw [abs_of_nonpos (by rw [neg_mul, neg_div]; exact neg_nonpos.mpr (by positivity) :
    -d*z/2 ≤ 0),neg_mul,neg_div,neg_neg,smul_eq_mul]

theorem off_point (v : ℝ) : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ v := by
  rw [ae_iff]
  simp

end Cut

end Zitter.BubbleChain
