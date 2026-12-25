/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnAverage

/-!
# The shell factor for tin at nuclear radii
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z R E u y B : ℝ}

theorem sn_conversion (hz : z ∈ Icc 0.3648676 0.3648677)
    (j : 0.00169 ≤ R) (h : u ≤ 1) (l : root z ≤ E) (e : E - root z ≤ 0.00000386)
    (t : 2 * y = (1 + 2 * u) * (E - root z) - (u - root z))
    (a : R * (u - E) ≤
      (2 * root z - 1) * y + (1 + 2 * u) * ((E - root z) ^ 2 / (1 - root z))) :
    4 / 3 * (u - root z) ≤ 3.8071 * (E - root z) := by
  obtain ⟨p, q, _⟩ := tin_window hz
  have d := sub_nonneg.mpr l
  by_contra! hc
  have b : 0 ≤ u - root z := by linarith
  have k : (E - root z) ^ 2 / (1 - root z) ≤ 0.0000561 * (E - root z) := by
    rw [div_le_iff₀ (by linarith only [q] : 0 < 1 - root z)]
    rw [sq]
    linarith only [mul_le_mul_of_nonneg_right e d, mul_le_mul_of_nonneg_right q d, d]
  have i := mul_le_mul_of_nonneg_right j (by linarith only [hc, d] : 0 ≤ u - E)
  have op : 0 ≤ 2 * root z - 1 := by linarith only [p]
  have yb : 2 * y ≤ 2.8621189 * (E - root z) - 0.99999228 * (u - root z) := by
    linarith only [t, mul_le_mul_of_nonneg_right q d, mul_le_mul_of_nonneg_left e b]
  have kg := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 3 by linarith only [h])
      (show 0 ≤ (E - root z) ^ 2 / (1 - root z) from
        div_nonneg (sq_nonneg _) (by linarith only [q]))
  linarith only [hc, d, i, a, kg, k, mul_le_mul_of_nonneg_left yb op,
    mul_le_mul_of_nonneg_right q d, mul_le_mul_of_nonneg_right p b]

theorem sn_shell_factor (hz : z ∈ Icc 0.3648676 0.3648677) (hB : B ≠ 0)
    (hr : snR ≤ R) (q : R ≤ 0.01204) (e : shellEnergy 1 z R - root z ≤ 0.00000386) :
    shellG 1 z B R - diracG z ≤ 3.8071 * (shellEnergy 1 z R - root z) := by
  have p := snR_pos.trans_le hr
  have z₀ : 0 < z := by linarith only [hz.1]
  have z₁ : z < 1 := by linarith only [hz.2]
  have f := shell_fit one_pos z₀ z₁ R
  have b := f.radial.beta_lt_one f.regular f.localized f.pos
  have v := f.radial.charge_virial f.regular f.localized f.mass f.bounds f.concave
  rw [div_one] at v
  have ew (r : ℝ) (hr : R ≤ r) := sn_weight_outside p hr
  have v₀ (r : ℝ) (_ : 0 < r) := simple_potential z₀ p.le r
  let C := (Ioc 0 R).indicator (density (orbital (singleShell z R.toNNReal) 1).P
    (orbital (singleShell z R.toNNReal) 1).Q)
  have i : IntegrableOn C (Ioi 0) :=
    ((f.localized.norm.mono_set Ioc_subset_Ioi_self).integrable_indicator
      measurableSet_Ioc).integrableOn
  have m := f.shell_virial p v₀
  rw [one_mul, ← inter_eq_right.mpr (show Ioc 0 R ⊆ Ioi 0 from Ioc_subset_Ioi_self),
    ← setIntegral_indicator measurableSet_Ioc] at m
  have w := f.sn_average p (sn_weight_cont R) ew i m (c := 0.386)
    (fun _ hr' n => f.sn_weight_cost hz p q v₀ hr' n)
  have j : 0.00169 ≤ 0.386 * z * R := by
    unfold snR at hr
    linarith only [mul_le_mul hz.1 hr (by norm_num) (by linarith only [hz.1] : 0 ≤ z)]
  have g := f.radial.inferred_mean f.regular f.localized one_pos hB
  rw [inferred] at g
  have l := f.floor
  rw [one_mul] at l
  have u := sn_conversion hz j b.le l e (a := w) (by linarith only [v])
  rw [shellG, magneticG, diracG, shellEnergy]
  linarith only [g, u]

end Zitter.BoundElectron
