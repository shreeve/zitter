/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnQuotient

/-!
# Integrating a controlled quadratic loss from a boundary to infinity
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {r z : ℝ} {V : ℝ → ℝ} {a : Orbital}

/-- Subtract the comparison trace and add the linear allowance for the
denominator. At r = 1 the trace then joins the negative exterior trace. -/
def snBudget (z : ℝ) (a : Orbital) (r : ℝ) :=
  0.00003447 * (a.E - root z) * (r - 1) -
    tinTrace z a r / (1 + snAux (2 * root z) r * tinTrace z a r)

theorem Fits.sn_segment (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    {R : ℝ} (l : 0 < R) (t : tinTrace z a R ≤ 0.00001706015)
    (v : ∀ r, R ≤ r → V r = point z r) (d : r ∈ Icc R 1) :
    ∃ y, HasDerivAt (snBudget z a) y r ∧ (a.E - root z) * ground 1 z r ^ 2 ≤ y := by
  have hr := l.trans_le d.1
  have g : 0 ≤ a.E - root z := by linarith only [f.floor]
  have h := v r d.1
  have e : 1.8621187 + 0.7297352 / r ≤ mixing 1 a.E z V r := by
    rw [mixing, h, point, neg_div, sub_neg_eq_add, one_mul, add_assoc, ← add_div]
    exact add_le_add (by linarith only [(tin_window hz).1, f.floor])
      (div_le_div_of_nonneg_right (by linarith only [hz.1]) hr.le)
  have i := (sn_slope_bound hz hr).trans e
  obtain ⟨x, b, _, j⟩ := f.sn_deriv hr h
  obtain ⟨p, q⟩ := sn_aux_bound f.charge hr d.2
  have k := f.tin_trace hr
  have u := (f.sn_trace_drop l v (mem_Ici.mpr le_rfl) d.1 d.1).trans t
  have w : x + snSlope (2 * root z) r * tinTrace z a r ^ 2 ≤
      -((a.E - root z) * ground 1 z r ^ 2) := by
    rw [tinTrace]
    linarith only [j, mul_le_mul_of_nonneg_right i
      (sq_nonneg (ground 1 z r * (tilt z a.P a.Q r / parallelPart z a.P a.Q r)))]
  obtain ⟨y, s, c⟩ := quotient_upper b (sn_aux_deriv _ hr) k p (by positivity) w
  refine ⟨_, (((hasDerivAt_id' r).sub_const 1).const_mul (0.00003447 * (a.E - root z))).sub s, ?_⟩
  linarith only [c, mul_le_mul_of_nonneg_left (mul_le_mul q u k (by norm_num)) g, g]

theorem Fits.sn_allowance (f : Fits 1 z V a) (hz : z ∈ Icc 0.3648676 0.3648677)
    {R : ℝ} (l : 0 < R) (h : R ≤ 1) (t : tinTrace z a R ≤ 0.00001706015)
    (v : ∀ r, R ≤ r → V r = point z r) :
    (a.E - root z) * ((∫ r in Ioi R, ground 1 z r ^ 2) - 0.00003447) ≤
      tinTrace z a R / (1 + snAux (2 * root z) R * tinTrace z a R) := by
  have g : 0 ≤ a.E - root z := by linarith only [f.floor]
  have i := (ground_sq_int f.mass f.charge f.subcritical).1
  have y := joined_bound (H := snBudget z a) (G := fun r => -tinTrace z a r) h
    ((i.mono_set (Ioi_subset_Ioi l.le)).integrable.const_mul (-(a.E - root z)))
    (fun r hr => by simpa only [neg_mul, neg_neg] using f.sn_segment hz l t v hr)
    (fun r hr => by
      obtain ⟨x, d, k, _⟩ := f.sn_deriv (zero_lt_one.trans_le hr) (v r (h.trans hr))
      exact ⟨_, d.neg, by rw [neg_mul]; exact neg_le_neg k⟩)
    (by simp [snBudget, sn_zero]) (by
      have e : Tendsto (tinTrace z a) atTop (𝓝 0) :=
        riccati_endpoint (ground_regular f.mass f.charge f.subcritical).rightP
          (eventually_gt_atTop 0) (fun r hr => frame_sign f.charge (f.pos _ hr)
            (f.lower _ hr).1 (f.lower _ hr).2)
      simpa using e.neg)
  rw [snBudget, integral_const_mul] at y
  linarith only [y, mul_nonneg g l.le]

end Zitter.BoundElectron
