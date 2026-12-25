/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinTrade

/-!
# Local control using two different bounds for the same source term
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z E r : ℝ} {a : Orbital} {V W P Q : ℝ → ℝ}

/-- Missing charge weighted by the local comparison of component ratios. -/
def tinLoss (m z : ℝ) (V : ℝ → ℝ) (r : ℝ) :=
  tinWeight (m * z * r) * missing z V r

theorem Fits.tin_order (h : Fits m z V a) : AntitoneOn (tinLoss m z V) (Ioi 0) := by
  intro x hx y hy t
  have b := mul_pos h.mass h.charge
  exact mul_le_mul (tin_weight_order (mul_pos b hx) (mul_pos b hy)
    (mul_le_mul_of_nonneg_left t b.le)) (sub_le_sub_left (h.source.charge hx hy t) _)
    (missing_strength hy (h.bounds _ hy)).1 (tin_weight_range (mul_pos b hx)).1

theorem Fits.tin_int (h : Fits m z V a) {F : ℝ → ℝ} (j : ContinuousOn F (Ioi 0))
    (i : IntegrableOn F (Ioi 0)) :
    IntegrableOn (fun r => tinLoss m z V r * F r) (Ioi 0) := by
  have b := mul_pos h.mass h.charge
  have c : ContinuousOn (fun r => tinWeight (m * z * r)) (Ioi 0) := by
    intro r hr
    have n := (mul_pos b (mem_Ioi.mp hr)).ne'
    have n' := pow_ne_zero 2 n
    unfold tinWeight
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have u : ContinuousOn (fun r => tinLoss m z V r * F r) (Ioi 0) :=
    (c.mul (continuousOn_const.sub (h.concave.continuousOn isOpen_Ioi))).mul j
  apply Integrable.mono' (i.integrable.norm.const_mul (3 * z))
    (u.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  obtain ⟨d, e⟩ := missing_strength hr (h.bounds r hr)
  obtain ⟨f, g⟩ := tin_weight_range (mul_pos b hr)
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ tinLoss m z V r from mul_nonneg f d)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul g e d (by norm_num)) (norm_nonneg _)

theorem Fits.tin_local (h : Fits m z V a) (hr : 0 < r)
    (l : 1.862 ≤ 2 * root z) (d : 6 * (a.E / m - root z) ≤ 0.00018 * z ^ 2) :
    let A := 14 * (a.E / m - root z) / (1 - root z)
    ∃ y, HasDerivAt (fun s => s * turn z a.P a.Q s) y r ∧
      y ≤ 2 / 3 * z * (tinLoss m z V r * density a.P a.Q r) +
        A * (balance a.P a.Q r - root z * density a.P a.Q r) -
        2 / 3 * (turn z a.P a.Q r + deficitFlow z V a.P a.Q r) := by
  have hm := h.mass
  have hz := h.charge
  have hu := h.subcritical
  have g := root_pos hz hu
  have nd : 0 ≤ a.E / m - root z :=
    sub_nonneg.mpr ((le_div_iff₀ hm).mpr (by rw [mul_comm]; exact h.floor))
  obtain ⟨q, b⟩ := h.lower _ hr
  obtain ⟨f, v, _⟩ := frame_sign hz (h.pos _ hr) q b
  have t := h.radial.tilt_control h.regular h.source h.pos hm hz hu h.floor h.bound h.bounds hr
  have tt : z * turn z a.P a.Q r ≤
      (a.E / m - root z) * majorant (m * z) r * swing z a.P a.Q r := by
    unfold turn swing
    linarith only [mul_le_mul_of_nonneg_right t
      (by positivity : 0 ≤ (1 + root z) * tilt z a.P a.Q r)]
  have nt : 0 ≤ turn z a.P a.Q r := by unfold turn; positivity
  have s := tin_tail hm hz hu hr nt (by unfold swing; positivity) nd (swing_limit hz hu q b) tt
  have j := mul_le_mul_of_nonneg_left (h.tin_swing hr l d) (missing_strength hr (h.bounds r hr)).1
  refine ⟨_, h.radial.turn_deriv hz hu hr, ?_⟩
  rw [show a.E - m * root z = m * (a.E / m - root z) by field_simp, deficitFlow,
    tinLoss, missing]
  linarith only [s, j, mul_le_mul_of_nonneg_right l nt, nt]

end Zitter.BoundElectron
