/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDilationRange

/-!
# Changing the length unit in a Fermi profile
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

theorem fermi_scale_radial (u a c : ℝ) (hs : 0 < s) (x : ℝ) :
    fermiRadial u (s * a) (s * c) (s * x) = s ^ 2 * fermiRadial u a c x := by
  rw [fermiRadial, fermiRadial, fermiInverse, fermiInverse, ← mul_sub,
    mul_div_mul_left _ _ hs.ne', mul_pow, mul_div_assoc]

theorem fermi_field (hz : 0 < z) (ha : 0 < a) (c r : ℝ) :
    shells (fermiSource z a c) r =
    - (∫ x in Ioi (0 : ℝ), fermiRadial 1 a c x / max r x) / fermiScale z a c := by
  have g := fermi_scale_pos hz ha c
  rw [fermiSource, ite_eq_left ⟨hz, ha⟩, shellMeasure_value
    (fermi_cont g _ _).measurable (fun _ hx => (fermi_pos g _ _ hx).le), neg_div, ← integral_div]
  apply congrArg Neg.neg
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [fermiRadial, fermiInverse, one_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem dilate_fermi (hz : 0 < z) (ha : 0 < a) (c : ℝ) (hs : 0 < s) :
    dilate (fermiSource z a c) s = fermiSource z (s * a) (s * c) := by
  apply shells_injective
  intro r hr
  have h (f : ℝ → ℝ) : (∫ x in Ioi (0 : ℝ), f x) = s * ∫ x in Ioi (0 : ℝ), f (s * x) := by
    simpa only [mul_zero, smul_eq_mul] using (integral_comp_mul_left_Ioi' f 0 hs).symm
  have k (x : ℝ) :
      fermiRadial 1 (s * a) (s * c) (s * x) / max r (s * x) =
        s * (fermiRadial 1 a c x / max (r / s) x) := by
    rw [fermi_scale_radial _ _ _ hs, show max r (s * x) = s * max (r / s) x by
      rw [mul_max_of_nonneg _ _ hs.le, mul_div_cancel₀ _ hs.ne'], sq, mul_assoc,
      mul_div_mul_left _ _ hs.ne', mul_div_assoc]
  rw [potential_dilate _ hs hr, fermi_field hz ha, fermi_field hz (mul_pos hs ha),
    h (fun x => fermiRadial 1 (s * a) (s * c) x / max r x), fermiScale, fermiScale,
    h (fermiRadial 1 (s * a) (s * c))]
  simp_rw [k, fermi_scale_radial 1 a c hs, integral_const_mul]
  rw [div_div_eq_mul_div, div_div_eq_mul_div]
  field_simp

end Zitter.BoundElectron
