/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTilt

/-!
# A pointwise bound on the turn away from the point spinor
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E z r t : ℝ} {V P Q : ℝ → ℝ}

/-- A scalar comparison function for the decaying endpoint. -/
def majorant (t r : ℝ) : ℝ := 1 + 2 / (t * r) + 2 / (t * r) ^ 2

theorem majorant_deriv (ht : 0 < t) (hr : 0 < r) :
    HasDerivAt (majorant t) (-t - (2 / r - t) * majorant t r) r := by
  have g := (hasDerivAt_id' r).const_mul t
  have q := (hasDerivAt_const r (2 : ℝ)).div g (mul_pos ht hr).ne'
  have v := (hasDerivAt_const r (2 : ℝ)).div (g.pow 2) (pow_ne_zero 2 (mul_pos ht hr).ne')
  refine ((q.const_add 1).add v).congr_deriv ?_
  simp only [majorant, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem majorant_tail (ht : 0 < t) : Tendsto (majorant t) atTop (𝓝 1) := by
  have a := tendsto_id.atTop_mul_const ht
  have b : Tendsto (fun r => t * r) atTop atTop := by
    simpa only [mul_comm, id_eq] using a
  have c : Tendsto (fun r => (t * r) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp b
  change Tendsto (fun r => 1 + 2 / (t * r) + 2 / (t * r) ^ 2) atTop (𝓝 1)
  simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add
    (b.const_div_atTop 2)).add (c.const_div_atTop 2)

theorem Radial.frame_envelope (h : Radial m E V P Q)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (hE : 0 < E) (he : E < m)
    (hr : 0 < r) (v : point z r ≤ V r ∧ V r ≤ 0)
    (p : 0 < P r) (q : 0 ≤ Q r) (b : Q r ≤ ratio z * P r) :
    ∃ y, HasDerivAt (fun s => majorant (m * z) s * (parallelPart z P Q s * ground m z s)) y r ∧
      y ≤ -(m * z) * (parallelPart z P Q r * ground m z r) := by
  have d := (h.parallel_deriv hz hu hr).mul (ground_deriv m z hr)
  refine ⟨_, (majorant_deriv (mul_pos hm hz) hr).mul d, ?_⟩
  obtain ⟨f, _, a⟩ := frame_sign hz p q b
  have i : mixing m E z V r * tilt z P Q r ≤
      (m * z + 2 * (1 - root z) / r) * parallelPart z P Q r :=
    (mul_le_mul_of_nonneg_left a (mixing_positive hm hE hz hu hr v.2).le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mixing_upper he hz hu hr v.1) f.le)
  have j : 2 * (root z / r - m * z) + (m * z + 2 * (1 - root z) / r) = 2 / r - m * z := by
    ring
  have g : 0 < majorant (m * z) r * ground m z r :=
    mul_pos (by unfold majorant; positivity) (ground_pos m z hr)
  linarith only [mul_le_mul_of_nonneg_right i g.le, congrArg
    (· * (majorant (m * z) r * parallelPart z P Q r * ground m z r)) j]

/-- A tail estimate valid all the way into the source. In particular it
does not require the field to become exactly Coulomb at any radius. -/
theorem Radial.tilt_control (h : Radial m E V P Q)
    (d : Regular P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (hr : 0 < r) :
    z * tilt z P Q r ≤ (E / m - root z) * majorant (m * z) r * parallelPart z P Q r := by
  let Δ := E / m - root z
  have ed : E - m * root z = m * Δ := by unfold Δ; field_simp
  have nd := nonneg_of_mul_nonneg_right (ed ▸ sub_nonneg.mpr he : 0 ≤ m * Δ) hm
  let H := fun s => Δ * (majorant (m * z) s * (parallelPart z P Q s * ground m z s)) -
    z * (tilt z P Q s * ground m z s)
  have l : Tendsto H atTop (𝓝 0) := by
    obtain ⟨a, b⟩ := frame_tail d z
    have g := (ground_regular hm hz hu).rightP
    simpa only [mul_zero, sub_zero] using
      (((majorant_tail (mul_pos hm hz)).mul (a.mul g)).const_mul Δ).sub ((b.mul g).const_mul z)
  have step (s : ℝ) (hs : 0 < s) : ∃ y, HasDerivAt H y s ∧ y ≤ 0 := by
    obtain ⟨q, b⟩ := h.compare_ratio d v p hm hz hu he hE hs
    obtain ⟨y, k, j⟩ := h.frame_envelope hm hz hu ((mul_pos hm (root_pos hz hu)).trans_le he)
      hE hs (w s hs) (p s hs) q b
    refine ⟨_, (k.const_mul Δ).sub
      (((h.tilt_deriv hz hu hs).mul (ground_deriv m z hs)).const_mul z),
      ?_⟩
    rw [ed]
    linarith only [mul_le_mul_of_nonneg_left j nd, mul_nonneg
      (sub_nonneg.mpr (w s hs).1) (mul_nonneg hz.le
        (mul_pos (frame_sign hz (p s hs) q b).1 (ground_pos m z hs)).le)]
  have a (s : ℝ) (hs : 0 < s) : HasDerivAt H (deriv H s) s ∧ deriv H s ≤ 0 := by
    obtain ⟨_, k, j⟩ := step s hs
    rw [k.deriv]
    exact ⟨k, j⟩
  have t := from_right hr l (fun s hs => (a s hs).1) (fun s hs => (a s (hr.trans_le hs)).2)
  apply le_of_mul_le_mul_right _ (ground_pos m z hr)
  unfold H Δ at t
  linarith only [t]

end Zitter.BoundElectron
