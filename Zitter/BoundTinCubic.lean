/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinMass

/-!
# Bounding the small component from inside a thin shell
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z L U R : ℝ} {a : Orbital} {V : ℝ → ℝ}

/-- A comparison polynomial for the regular solution. Only the potential
on the inside of R is used. -/
theorem Fits.inner_cubic (f : Fits m z V a)
    (h : ∀ r, 0 < r → r ≤ R →
      a.E - m - V r + (m + a.E - V r) * (a.Q r / a.P r) ^ 2 ≤ 3 * L + 5 * U * r ^ 2)
    (r : ℝ) (hr : 0 < r) (u : r ≤ R) : a.Q r / a.P r ≤ L * r + U * r ^ 3 := by
  let Y := fun s => a.Q s / a.P s
  let H := fun s : ℝ => (L * s ^ 3 + U * s ^ 5) - s ^ 2 * Y s
  have d (s : ℝ) (hs : 0 < s) :
      HasDerivAt H (s ^ 2 * (3 * L + 5 * U * s ^ 2 -
        (a.E - m - V s + (m + a.E - V s) * Y s ^ 2))) s := by
    refine (((((hasDerivAt_id' s).pow 3).const_mul L).add
      (((hasDerivAt_id' s).pow 5).const_mul U)).sub
        (((hasDerivAt_id' s).pow 2).mul (f.radial.ratio_deriv hs (f.pos _ hs)))).congr_deriv ?_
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
    simpa only [id_eq, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 5 ≠ 0), mul_zero,
      zero_add, sub_zero] using (((x.pow 3).const_mul L).add ((x.pow 5).const_mul U)).sub l
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  unfold H Y at t
  linarith only [t]

/-- A test shell in Compton units, slightly smaller than 4.625 / 386.17. -/
def tinR : ℝ := 0.01197658

theorem tinR_pos : 0 < tinR := by norm_num [tinR]

theorem tin_window (hz : z ∈ Icc 0.3648676 0.3648677) :
    1.8621187 ≤ 2 * root z ∧ 2 * root z ≤ 1.8621189 ∧ 0.1889468 ≤ ratio z ∧ ratio z ≤ 0.189 := by
  have a := hz.1
  have b := hz.2
  have p : 0 < z := by linarith
  have q : z < 1 := by linarith
  have d := root_sq p q
  have g := root_pos p q
  have u : 1.8621187 ≤ 2 * root z := by nlinarith only [g, d, pow_le_pow_left₀ p.le b 2]
  have v : 2 * root z ≤ 1.8621189 := by
    nlinarith only [g, d, pow_le_pow_left₀ (by norm_num) a 2]
  rw [ratio, le_div_iff₀ (by positivity : 0 < 1 + root z), div_le_iff₀ (by positivity)]
  exact ⟨u, v, by linarith only [v, a], by linarith only [u, b]⟩

end Zitter.BoundElectron
