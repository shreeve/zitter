/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagnetic

/-!
# A local comparison principle for two nodeless electron states
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Potentials of positive spherical sources get less negative outward. Also
the effective coupling -rV(r) cannot decrease as we move out. A point charge has
constant effective coupling. No radius or density profile enters. -/
structure Source (V : ℝ → ℝ) : Prop where
  potential : MonotoneOn V (Ioi 0)
  charge : MonotoneOn (fun r => -r * V r) (Ioi 0)

variable {m E E₁ E₂ a r : ℝ} {V W P Q F G : ℝ → ℝ}

theorem Source.nonpos (v : Source V) (hr : 0 < r) : V r ≤ 0 := by
  have h : V r ≤ V (2 * r) := v.potential hr (mem_Ioi.mpr (by linarith)) (by linarith)
  have t : -r * V r ≤ -(2 * r) * V (2 * r) :=
    v.charge hr (mem_Ioi.mpr (by linarith)) (by linarith)
  by_contra! hv
  nlinarith [mul_le_mul_of_nonneg_left h hr.le]

theorem source_point (ha : 0 < a) : Source (point a) := by
  constructor
  · intro r hr s hs hrs
    unfold point
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ha.le hr hrs
  · have h (r : ℝ) (hr : 0 < r) : -r * point a r = a := by
      unfold point
      field_simp
    intro r hr s hs _
    exact (h r hr).le.trans (h s hs).ge

theorem not_source_screened (ha : 0 < a) :
    ¬ Source (fun r => point a r / (1 + r)) := by
  intro v
  have e := v.charge (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.mpr (by norm_num))
    (show (2 : ℝ) ∈ Ioi 0 from mem_Ioi.mpr (by norm_num)) (by norm_num)
  norm_num [point] at e
  linarith

/-- A function rising all the way from zero cannot be negative. -/
theorem from_left {H D : ℝ → ℝ} (hr : 0 < r) (hl : Tendsto H (𝓝[>] 0) (𝓝 0))
    (hd : ∀ s, 0 < s → HasDerivAt H (D s) s)
    (hs : ∀ s, 0 < s → s ≤ r → 0 ≤ D s) : 0 ≤ H r := by
  have inc : MonotoneOn H (Ioc 0 r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1).hasDerivWithinAt)
      (fun t ht => hs t (interior_subset ht).1 (interior_subset ht).2)
  apply le_of_tendsto_of_tendsto hl tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with t ht ht'
  exact inc ⟨ht, (mem_Iio.mp ht').le⟩ ⟨hr, le_rfl⟩ (mem_Iio.mp ht').le

theorem downstream {H D : ℝ → ℝ} (hr : 0 < r)
    (hd : ∀ s, 0 < s → HasDerivAt H (D s) s)
    (hs : ∀ s, r ≤ s → D s ≤ 0) : AntitoneOn H (Ici r) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t ht => (hd t (hr.trans_le ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (hr.trans_le (interior_subset ht))).hasDerivWithinAt)
    (fun t ht => hs t (interior_subset ht))

theorem from_right {H D : ℝ → ℝ} (hr : 0 < r) (hl : Tendsto H atTop (𝓝 0))
    (hd : ∀ s, 0 < s → HasDerivAt H (D s) s)
    (hs : ∀ s, r ≤ s → D s ≤ 0) : 0 ≤ H r := by
  apply le_of_tendsto_of_tendsto hl tendsto_const_nhds
  filter_upwards [eventually_ge_atTop r] with t ht
  exact downstream hr hd hs (mem_Ici.mpr le_rfl) ht ht

/-- No sign condition on the lower component is an input. If rQ ever went negative
in the decreasing region, the upper component could no longer tend to zero. -/
theorem Radial.lower_nonneg (h : Radial m E V P Q) (b : Regular P Q)
    (hE : -m < E) (v : MonotoneOn V (Ioi 0)) (vn : ∀ r, 0 < r → V r ≤ 0)
    (p : ∀ r, 0 < r → 0 < P r) (hr : 0 < r) : 0 ≤ Q r := by
  have d (s : ℝ) (hs : 0 < s) : HasDerivAt (fun t => t * Q t)
      (s * (E - m - V s) * P s) s := by
    refine ((hasDerivAt_id' s).mul (h.lower s hs)).congr_deriv ?_
    field_simp
    ring
  by_cases e : 0 ≤ E - m - V r
  · have l : Tendsto (fun t => t * Q t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, zero_mul] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul b.leftQ
    have z := from_left hr l d (fun s hs hsr =>
      mul_nonneg (mul_nonneg hs.le (by linarith [v hs hr hsr])) (p s hs).le)
    exact nonneg_of_mul_nonneg_right z hr
  have dec := downstream hr d (fun s hs =>
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (hr.trans_le hs).le (by linarith [v hr (hr.trans_le hs) hs])) (p s (hr.trans_le hs)).le)
  by_contra! n
  have neg (s : ℝ) (hs : r ≤ s) : Q s < 0 := by
    have g := (dec (mem_Ici.mpr le_rfl) hs hs).trans_lt (mul_neg_of_pos_of_neg hr n)
    exact neg_of_mul_neg_right g (hr.trans_le hs).le
  have t : 0 ≤ -P r := by
    apply from_right hr (by simpa only [Pi.neg_def, neg_zero] using b.rightP.neg)
      (fun s hs => (h.upper s hs).neg)
    intro s hs
    have hh := hr.trans_le hs
    exact neg_nonpos.mpr (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by linarith [vn s hh]) (neg s hs).le).trans
        (div_nonneg (p s hh).le hh.le)))
  linarith [p r hr]

/-- Exact two-state Lagrange identity at arbitrary energies in different central fields. -/
theorem Radial.wronskian (h : Radial m E₁ V P Q) (g : Radial m E₂ W F G)
    (hr : 0 < r) :
    HasDerivAt (fun s => P s * G s - Q s * F s)
      ((E₂ - E₁ + V r - W r) * (P r * F r + Q r * G r)) r := by
  refine (((h.upper r hr).mul (g.lower r hr)).sub
    ((h.lower r hr).mul (g.upper r hr))).congr_deriv ?_
  ring

/-- If the difference of the two local kinetic energies changes from positive to
negative at most once, the two component ratios are ordered everywhere. -/
theorem Radial.compare (h : Radial m E₁ V P Q) (g : Radial m E₂ W F G)
    (b : Regular P Q) (c : Regular F G)
    (ho : ∀ s, 0 < s → 0 ≤ P s * F s + Q s * G s)
    (cross : ∀ s t, 0 < s → s ≤ t → E₂ - E₁ + V s - W s < 0 →
      E₂ - E₁ + V t - W t ≤ 0) (hr : 0 < r) : Q r * F r ≤ P r * G r := by
  apply sub_nonneg.mp
  have d := fun s hs => h.wronskian g (r := s) hs
  by_cases e : ∀ s, 0 < s → s ≤ r → 0 ≤ E₂ - E₁ + V s - W s
  · have l := (b.leftP.mul c.leftQ).sub (b.leftQ.mul c.leftP)
    exact from_left (H := fun s => P s * G s - Q s * F s) hr (by simpa using l) d
      (fun t ht htr => mul_nonneg (e t ht htr) (ho t ht))
  push Not at e
  obtain ⟨s, hs, hsr, he⟩ := e
  have ar := (b.rightP.mul c.rightQ).sub (b.rightQ.mul c.rightP)
  exact from_right (H := fun s => P s * G s - Q s * F s) hr (by simpa using ar) d
    (fun t ht =>
      mul_nonpos_of_nonpos_of_nonneg (cross s t hs (hsr.trans ht) he) (ho t (hr.trans_le ht)))

end Zitter.BoundElectron
