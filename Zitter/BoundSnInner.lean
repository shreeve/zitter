/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnNormalization

/-!
# A polynomial lower solution in the constant interior potential
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {R m z L U W : ℝ} {a : Orbital} {V : ℝ → ℝ}

/-- A polynomial below the regular component ratio whenever the source
term in its differential equation dominates the indicated polynomial. -/
theorem Fits.inner_quintic (f : Fits m z V a)
    (h : ∀ r, 0 < r → r ≤ R →
      3 * L + 5 * U * r ^ 2 + 7 * W * r ^ 4 ≤
        a.E - m - V r + (m + a.E - V r) * (a.Q r / a.P r) ^ 2)
    (r : ℝ) (hr : 0 < r) (u : r ≤ R) : L * r + U * r ^ 3 + W * r ^ 5 ≤ a.Q r / a.P r := by
  let Y := fun s => a.Q s / a.P s
  let H := fun s : ℝ => s ^ 2 * Y s - (L * s ^ 3 + U * s ^ 5 + W * s ^ 7)
  have d (s : ℝ) (hs : 0 < s) :
      HasDerivAt H (s ^ 2 * (a.E - m - V s + (m + a.E - V s) * Y s ^ 2 -
        (3 * L + 5 * U * s ^ 2 + 7 * W * s ^ 4))) s := by
    refine ((((hasDerivAt_id' s).pow 2).mul (f.radial.ratio_deriv hs (f.pos _ hs))).sub
      (((((hasDerivAt_id' s).pow 3).const_mul L).add
        (((hasDerivAt_id' s).pow 5).const_mul U)).add
          (((hasDerivAt_id' s).pow 7).const_mul W))).congr_deriv ?_
    simp only [Y, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have x := tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have l : Tendsto (fun s => s ^ 2 * Y s) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using x.pow 2 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using
        mul_nonneg (sq_nonneg _) (div_nonneg (f.lower _ hs).1 (f.pos _ hs).le)
    · filter_upwards [self_mem_nhdsWithin] with s hs using
        mul_le_of_le_one_right (sq_nonneg _)
          ((div_le_one (f.pos _ hs)).mpr (f.components s hs).2.le)
  have t : 0 ≤ H r := by
    refine from_left hr ?_ d (fun s hs sr =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h s hs (sr.trans u))))
    simpa only [id_eq, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 5 ≠ 0),
      zero_pow (by decide : 7 ≠ 0), mul_zero, zero_add, sub_zero] using
      l.sub ((((x.pow 3).const_mul L).add ((x.pow 5).const_mul U)).add ((x.pow 7).const_mul W))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  unfold H Y at t
  linarith only [t]

/-- A comparison radius just above 4.6342 / 386.15 in mass-one units. -/
def snR : ℝ := 0.01200104

theorem snR_pos : 0 < snR := by norm_num [snR]

theorem Fits.sn_inside (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677)
    (v : ∀ r, 0 < r → r ≤ snR → V r = -(z * snR⁻¹))
    (r : ℝ) (hr : 0 < r) (u : r ≤ snR) :
    30.3340575 + 32.3340575 * (a.Q r / a.P r) ^ 2 ≤
      a.E - 1 - V r + (1 + a.E - V r) * (a.Q r / a.P r) ^ 2 := by
  have b : 30.3340575 ≤ a.E - 1 - V r := by
    rw [v r hr u, snR]
    linarith only [f.floor, (tin_window hz).1, hz.1]
  exact add_le_add b (mul_le_mul_of_nonneg_right (by linarith only [b]) (sq_nonneg _))

theorem Fits.sn_boundary (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677)
    (v : ∀ r, 0 < r → r ≤ snR → V r = -(z * snR⁻¹)) :
    tilt z a.P a.Q snR / parallelPart z a.P a.Q snR ≤ 0.0649389 := by
  have b (r : ℝ) (hr : 0 < r) (u : r ≤ snR) : 10.1113525 * r ≤ a.Q r / a.P r := by
    have i := f.inner_quintic (L := 10.1113525) (U := 0) (W := 0) (R := snR)
      (fun s hs d => by linarith only [f.sn_inside hz v s hs d, sq_nonneg (a.Q s / a.P s)]) r hr u
    simpa using i
  have c (r : ℝ) (hr : 0 < r) (u : r ≤ snR) :
      10.1113525 * r + 661.163 * r ^ 3 ≤ a.Q r / a.P r := by
    have i := f.inner_quintic (L := 10.1113525) (U := 661.163) (W := 0) (R := snR)
      (fun s hs d => by
        linarith only [f.sn_inside hz v s hs d, pow_le_pow_left₀ (by positivity) (b s hs d) 2,
          sq_nonneg s]) r hr u
    simpa using i
  have i := f.inner_quintic (L := 10.1113525) (U := 661.163) (W := 61760) (R := snR)
    (fun s hs d => by
      linarith only [f.sn_inside hz v s hs d, pow_le_pow_left₀ (by positivity) (c s hs d) 2,
        sq_nonneg s, pow_pos hs 4, pow_pos hs 6]) snR snR_pos le_rfl
  have l : 0.1225049 ≤ a.Q snR / a.P snR := le_trans (by norm_num [snR]) i
  have k : ratio z ≤ 0.18894692 := by
    rw [ratio, div_le_iff₀ (by have := root_pos f.charge f.subcritical; positivity)]
    linarith only [hz.2, (tin_window hz).1]
  have p := f.pos _ snR_pos
  have q := f.lower _ snR_pos
  rw [div_le_iff₀ (frame_sign f.charge p q.1 q.2).1, tilt, parallelPart]
  linarith only [(le_div_iff₀ p).mp l, mul_le_mul_of_nonneg_right k p.le,
    mul_le_mul_of_nonneg_right (tin_window hz).2.2.1 q.1, p]

end Zitter.BoundElectron
