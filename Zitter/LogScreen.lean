/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenShoot
import Zitter.ScreenIntegral

/-!
# Infrared-regulated logarithmic polarization in the max kernel

Use the regulator in Bloch, hep-ph/0208074, Eq. (4.7), with one
active species and a sharp radial cutoff. The numerical comparison is
with the value in the survey. A different angular prescription or
kernel need not obey this theorem.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {s T : ℝ} {M J : ℝ → ℝ}

/-- Infrared-regulated logarithmic polarization. In units M(0) = 1
the bare inverse coupling in units 3π is s - T. -/
def logScreen (s x : ℝ) := s - log (1 + x)

/-- Logarithmic slope associated with the regulated logarithm. -/
def logSlope (x : ℝ) := x / (1 + x)

theorem log_screen_tail (s t : ℝ) :
    logScreen s (exp t) ∈ Icc (s - t - 1 / exp t) (s - t) := by
  have hp := exp_pos t
  have lo := log_le_log hp (by linarith : exp t ≤ 1 + exp t)
  have hi := log_le_sub_one_of_pos (by positivity : 0 < (1 + exp t) / exp t)
  rw [log_div (by positivity) hp.ne', log_exp, add_div, div_self hp.ne'] at hi
  rw [log_exp] at lo
  unfold logScreen
  constructor <;> linarith

private theorem log_screen_lower (s : ℝ) {x t : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc 0 (exp t)) :
    s - t - 1 ≤ logScreen s x := by
  have he : logScreen s (exp t) ≤ logScreen s x := sub_le_sub_left
    (log_le_log (by linarith [hx.1]) (by linarith [hx.2])) _
  have hp := (one_div_le_one_div_of_le zero_lt_one (one_le_exp ht))
  linarith [(log_screen_tail s t).1]

/-- The regulated nonlinear model has positive zero-source solutions at
arbitrarily large hierarchies as s increases. The ultraviolet boundary
is obtained by shooting, with no electron mass used as input. -/
theorem log_screen_exists (hs : 107 ≤ s) :
    ∃ T ∈ Ioc 86 (s - 4.71), ∃ M J, RunningGap T (logScreen s) logSlope M J ∧ M 0 = 1 := by
  have h1 : 0 ≤ s - 4.71 := by linarith
  have h2 (x : ℝ) (hx : x ∈ Icc 0 (exp (s - 4.71))) : 0 < 1 + x := by linarith [hx.1]
  refine screen_shoot (by linarith) ?_ ?_ ?_ ?_ ?_
    (by linarith [(log_screen_tail s (s - 4.71)).2]) ?_ ?_ ?_
  · exact continuousOn_const.sub ((continuousOn_const.add continuousOn_id).log
      (fun x hx => (h2 _ hx).ne'))
  · exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun x hx => (h2 _ hx).ne')
  · intro x hx
    linarith [log_screen_lower s h1 hx]
  · intro x hx
    have he : x ∈ Icc 0 (exp 0) := by simpa using hx
    linarith [log_screen_lower s le_rfl he]
  · intro x hx
    linarith [log_screen_lower s (by norm_num : (0 : ℝ) ≤ 86) hx]
  · intro x hx
    have hp := h2 x (Ioo_subset_Icc_self hx)
    have hx' := hx.1
    refine ((((hasDerivAt_id' x).const_add 1).log hp.ne').const_sub s).congr_deriv ?_
    unfold logSlope
    field_simp
  · intro x hx
    exact ⟨div_nonneg hx.1 (h2 _ hx).le, (div_le_one (h2 _ hx)).mpr (by linarith)⟩
  · intro x hx
    have hp := zero_lt_one.trans hx.1
    unfold logSlope
    field_simp
    linarith

/-- For the regulated law the bare and endpoint effective couplings have
the same nine-place rounding whenever T ≥ 86. -/
theorem log_screen_nine (g : RunningGap T (logScreen s) logSlope M J) (ht : 86 ≤ T) :
    3 * π / (s - T) ∈ Ioo 1.9995341675 1.9995341685 := by
  obtain ⟨h1, h2⟩ := (g.endpoint ht).1
  obtain ⟨h3, h4⟩ := log_screen_tail s T
  have he := screen_tail (t := T) (by linarith)
  have hu := (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 6) (exp_pos T).le).trans he
  apply screen_nine_places
  constructor <;> linarith

/-- The rounded value 1.999534163 reported in a literature survey cannot
be the nine-place rounding for this kernel at these hierarchies. -/
theorem log_screen_rounding_test (g : RunningGap T (logScreen s) logSlope M J) (ht : 86 ≤ T) :
    0.0000000045 < 3 * π / (s - T) - 1.999534163 := by
  linarith [(log_screen_nine g ht).1]

end Zitter.MassScale
