/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannel

/-!
# No extra boundary condition in positive angular channels
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z k E r : ℝ} {V P Q : ℝ → ℝ} {a : Orbital}

/-- At the singular endpoint, control the angular boundary term by the
ordinary regular condition, without imposing a power law. -/
theorem Channel.origin_bound {B : ℝ} (h : Channel k m E V P Q) (b : Regular P Q)
    (v : Source V) (hk : 1 ≤ k) (e : -m < E) (u : E ≤ B) :
    Tendsto (fun r => P r ^ 2 / angularScale m B V r) (𝓝[>] 0) (𝓝 0) := by
  have w (r : ℝ) (hr : 0 < r) : 0 < angularScale m B V r := by
    rw [angularScale_eq]
    exact mul_pos (by linarith only [e,u,v.nonpos hr]) hr
  obtain ⟨R, hR, j⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((b.leftQ.pow 2).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) ^ 2 < 1)))
  have i := b.leftP.abs
  rw [abs_zero] at i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds i ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs using
      div_nonneg (sq_nonneg _) (w _ hs).le
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (mem_Ioi.mp hR))] with r hr hrR
  change 0 < r at hr
  let T := angularScale m B V r
  have t : 0 < T := w _ hr
  have p : 0 ≤ r * T ^ 2 - r * P r ^ 2 := by
    let H := fun s : ℝ => s * T ^ 2 - s * P s ^ 2
    let D := fun s : ℝ => T ^ 2 + (2 * k - 1) * P s ^ 2 +
      2 * angularScale m E V s * Q s * P s
    have x := tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    have l : Tendsto H (𝓝[>] 0) (𝓝 0) := by
      simpa using ((x.mul_const (T ^ 2)).sub (x.mul (b.leftP.pow 2)))
    have d (s : ℝ) (hs : 0 < s) : HasDerivAt H (D s) s := by
      refine (((hasDerivAt_id' s).mul_const (T ^ 2)).sub
        ((hasDerivAt_id' s).mul ((h.upper s hs).pow 2))).congr_deriv ?_
      simp only [D, angularScale_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp
      ring
    apply from_left hr l d
    intro s hs sr
    have y : Q s ^ 2 < 1 := j ⟨hs, sr.trans (le_of_lt hrR)⟩
    have z' : 0 ≤ angularScale m E V s := by
      rw [angularScale_eq]
      exact mul_nonneg (by linarith [v.nonpos hs]) hs.le
    have l' : angularScale m E V s ≤ T := by
      unfold T angularScale
      exact add_le_add (mul_le_mul (by linarith) sr hs.le (by linarith))
        (v.charge hs hr sr)
    have o := (mul_le_of_le_one_right (sq_nonneg (angularScale m E V s)) y.le).trans
      (pow_le_pow_left₀ z' l' 2)
    unfold D
    linarith only [o, sq_nonneg (P s + angularScale m E V s * Q s),
      mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (P s))]
  have q := (mul_le_mul_iff_right₀ hr).mp (sub_nonneg.mp p)
  have v : |P r| ≤ T := le_of_sq_le_sq (by rwa [sq_abs]) t.le
  rw [div_le_iff₀ t]
  exact (sq_abs (P r)).symm.le.trans
    ((sq (|P r|)).le.trans (mul_le_mul_of_nonneg_left v (abs_nonneg _)))

theorem Channel.origin (h : Channel k m E V P Q) (b : Regular P Q)
    (f : Fits m z V a) (hk : 1 ≤ k) (e : -m < E) (u : E ≤ a.E) :
    Tendsto (fun r => P r ^ 2 / angularScale m a.E V r) (𝓝[>] 0) (𝓝 0) := by
  exact h.origin_bound b f.source hk e u

theorem Fits.scale_top (f : Fits m z V a) : Tendsto (angularScale m a.E V) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_id.const_mul_atTop (add_pos f.mass f.energy))
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr hr.le) (f.bounds r hr).2)

end Zitter.BoundElectron
