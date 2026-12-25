/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSourceFidelity

/-!
# A universal integrable envelope for the normalized Coulomb density
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r Z : ℝ} {V : ℝ → ℝ} {a : Orbital}

theorem Fits.local_law (f : Fits m z V a) (hr : 0 < r) :
    radialLaw a.P a.Q r ≤ 3 / r := by
  let n := radialLaw a.P a.Q
  have w := f.radial.weight_pos f.regular f.localized
  have i : IntegrableOn (fun s => n r / r ^ 2 * s ^ 2) (Ioc 0 r) :=
    (continuous_const.mul (continuous_id.pow 2)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have j := f.law.1.mono_set (show Ioc 0 r ⊆ Ioi (0 : ℝ) from Ioc_subset_Ioi_self)
  have h : (∫ s in Ioc (0 : ℝ) r, n r / r ^ 2 * s ^ 2) ≤ 1 := by
    refine (setIntegral_mono_on i j measurableSet_Ioc ?_).trans ?_
    · intro s hs
      have p := hs.1
      have k := (f.spatial_decreasing f).antitoneOn p hr hs.2
      change n r / r ^ 2 * s ^ 2 ≤ n s
      simp only [n, radialLaw, density, spatialPair, mixed, ← sq] at k ⊢
      field_simp at k ⊢
      linarith only [k]
    · rw [← f.law.2.1]
      exact setIntegral_mono_set f.law.1
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (f.law.2.2 s hs).le)
        (Eventually.of_forall fun _ h => h.1)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hr.le, integral_pow] at h
  norm_num at h
  change n r ≤ 3 / r
  field_simp at h ⊢
  linarith only [h]

theorem Fits.law_growth (f : Fits m z V a) (h : z ≤ Z) :
    MonotoneOn (fun s => radialLaw a.P a.Q s / ground m Z s ^ 2) (Ioi 0) := by
  have w := f.radial.weight_pos f.regular f.localized
  have j : root Z ≤ root z :=
    Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ f.charge.le h 2) _)
  have d (s : ℝ) (hs : 0 < s) := (((f.mixed_log f hs).1.div_const (weight a.P a.Q)).fun_div
    ((ground_deriv m Z hs).pow 2) (pow_ne_zero 2 (ground_pos m Z hs).ne'))
  have e : density a.P a.Q = mixed a a := by ext; simp only [density, mixed, sq]
  simp only [radialLaw, e]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun _ hs => (d _ hs).continuousAt.continuousWithinAt)
    (fun _ hs => (d _ (interior_subset hs)).hasDerivWithinAt) ?_
  intro s hs
  have p : 0 < s := interior_subset hs
  have g := ground_pos m Z p
  have y := mul_le_mul_of_nonneg_right
    (show 2 * (root Z / s - m * Z) ≤ 2 * (root z / s - m * z) by
      linarith only [div_le_div_of_nonneg_right j p.le, mul_le_mul_of_nonneg_left h f.mass.le])
    (f.pair_pos f p).le
  have u := y.trans (f.mixed_log f p).2
  apply div_nonneg _ (sq_nonneg _)
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp at u ⊢
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (ground m Z s))]

def lawEnvelope (m Z r : ℝ) :=
  3 / (ground m Z 1) ^ 2 * (ground m Z r ^ 2 / r) + 12 * (r + 1) ^ (-2 : ℝ)

theorem lawEnvelope_int (hm : 0 < m) (hz : 0 < Z) (hu : Z < 1) :
    IntegrableOn (lawEnvelope m Z) (Ioi 0) := by
  have t := root_pos hz hu
  have u : IntegrableOn (fun r => ground m Z r ^ 2 / r) (Ioi 0) := by
    refine IntegrableOn.congr_fun (power_int (s := 2 * root Z - 1)
      (by linarith) (show 0 < 2 * (m * Z) by positivity)) ?_ measurableSet_Ioi
    intro r hr
    dsimp only
    rw [Real.rpow_sub_one (mem_Ioi.mp hr).ne', ground_sq _ _ hr, neg_mul]
    ring
  have v := integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
    (by norm_num : -(1 : ℝ) < 0)
  exact (u.integrable.const_mul _).add (v.integrable.const_mul _)

theorem Fits.law_envelope (f : Fits m z V a) (h : z ≤ Z) (hr : 0 < r) :
    radialLaw a.P a.Q r / r ≤ lawEnvelope m Z r := by
  have p := ground_pos m Z hr
  have q := ground_pos m Z one_pos
  unfold lawEnvelope
  rcases le_total r 1 with v|v
  · have u := (f.law_growth h hr (mem_Ioi.mpr one_pos) v).trans
      (div_le_div_of_nonneg_right (f.local_law one_pos) (sq_nonneg _))
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [div_one] at u
    field_simp at u ⊢
    linarith only [u]
  refine le_add_of_nonneg_of_le (by positivity)
    ((div_le_div_of_nonneg_right (f.local_law hr) hr.le).trans ?_)
  rw [rpow_neg (by positivity), rpow_two]
  field_simp
  nlinarith

end Zitter.BoundElectron
