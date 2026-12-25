/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSourceAngle

/-!
# Stability of the normalized 1s amplitudes at fixed energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r R D ε : ℝ} {V W : ℝ → ℝ} {a b : Orbital}

theorem Fits.source_log (f : Fits m z V a) (g : Fits m z W b)
    (e : b.E = a.E) (p : 0 ≤ ε) (v : ∀ s, 0 < s → |W s - V s| ≤ ε / s)
    (hd : 0 < D) (h : r ∈ Icc D R) (i : 1 ∈ Icc D R) :
    |log (b.P r) - log (a.P r)| ≤
      ((2 * m + z / D) * (exp (2 * m * z * R) / root z) + 1 / D) * ε * |r - 1| := by
  let K := exp (2 * m * z * R) / root z
  let L := fun s => (m + a.E - V s) * (a.Q s / a.P s - b.Q s / b.P s) +
    (W s - V s) * (b.Q s / b.P s)
  have l (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun x => log (b.P x) - log (a.P x)) (L s) s := by
    refine ((g.log_deriv hs).fun_sub (f.log_deriv hs)).congr_deriv ?_
    unfold L
    rw [e]
    ring
  have k (s : ℝ) (hs : s ∈ Icc D R) : ‖L s‖ ≤ ((2 * m + z / D) * K + 1 / D) * ε := by
    have t := hd.trans_le hs.1
    have w := f.bounds s t
    have y : 0 < m + a.E - V s := by linarith only [f.mass, f.energy, w.2]
    have j : m + a.E - V s ≤ 2 * m + z / D := by
      rw [point, neg_div] at w
      linarith only [f.bound, w.1, div_le_div_of_nonneg_left f.charge.le hd hs.1]
    have q : |b.Q s / b.P s| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (g.components s t).1 (g.pos s t).le)]
      exact (div_le_one (g.pos s t)).mpr (g.components s t).2.le
    unfold L
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos y, abs_sub_comm, abs_mul, add_mul, mul_assoc]
    refine add_le_add (mul_le_mul j (f.source_angle g e p v t hs.2)
      (abs_nonneg _) (y.le.trans j)) ((mul_le_of_le_one_right (abs_nonneg _) q).trans ?_)
    rw [one_div, inv_mul_eq_div]
    exact (v s t).trans (div_le_div_of_nonneg_left p hd hs.1)
  have d := (convex_Icc D R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (hs : s ∈ Icc D R) => (l s (hd.trans_le hs.1)).hasDerivWithinAt) k i h
  simpa only [K, g.scale, f.scale, sub_self, sub_zero, Real.norm_eq_abs] using d

variable {ι : Type*} {l : Filter ι}

theorem small_source_error {u β : ι → ℝ} {c x : ℝ} (t : Tendsto β l (𝓝 0))
    (k : ∀ᶠ i in l, |u i - x| ≤ c * β i) : Tendsto u l (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using t.const_mul c) (Eventually.of_forall fun _ => dist_nonneg) ?_
  simpa only [Real.dist_eq] using k

theorem Fits.source_amplitudes (f : Fits m z V a)
    {ψ : ι → Orbital} {U : ι → ℝ → ℝ} {β : ι → ℝ}
    (t : Tendsto β l (𝓝 0)) (k : ∀ᶠ i in l, Fits m z (U i) (ψ i) ∧ (ψ i).E = a.E ∧
      0 ≤ β i ∧ ∀ s, 0 < s → |U i s - V s| ≤ β i / s) (hr : 0 < r) :
    Tendsto (fun i => (ψ i).P r) l (𝓝 (a.P r)) ∧
      Tendsto (fun i => (ψ i).Q r) l (𝓝 (a.Q r)) := by
  let R := max r 1
  let D := min r 1
  let K := exp (2 * m * z * R) / root z
  have w : r ∈ Icc D R := ⟨min_le_left _ _, le_max_left _ _⟩
  have j : 1 ∈ Icc D R := ⟨min_le_right _ _, le_max_right _ _⟩
  have v : 0 < D := lt_min hr one_pos
  have y : Tendsto (fun i => (ψ i).Q r / (ψ i).P r) l (𝓝 (a.Q r / a.P r)) := by
    refine small_source_error (c := K) t ?_
    filter_upwards [k] with i hi
    exact f.source_angle hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hr w.2
  have h : Tendsto (fun i => log ((ψ i).P r)) l (𝓝 (log (a.P r))) := by
    refine small_source_error (c := ((2 * m + z / D) * K + 1 / D) * |r - 1|) t ?_
    filter_upwards [k] with i hi
    rw [mul_right_comm]
    exact f.source_log hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 v w j
  have p : Tendsto (fun i => (ψ i).P r) l (𝓝 (a.P r)) := by
    have x := Real.continuous_exp.continuousAt.tendsto.comp h
    rw [exp_log (f.pos _ hr)] at x
    refine x.congr' ?_
    filter_upwards [k] with i hi using exp_log (hi.1.pos _ hr)
  have x := y.mul p
  rw [div_mul_cancel₀ _ (f.pos r hr).ne'] at x
  refine ⟨p, x.congr' ?_⟩
  filter_upwards [k] with i hi using div_mul_cancel₀ _ (hi.1.pos r hr).ne'

end Zitter.BoundElectron
