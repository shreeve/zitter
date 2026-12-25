/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFraction

/-!
# From spherical charge distributions to the comparison hypotheses
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Energy in a mixture of electrostatic shells. The input measure is positive
charge by shell radius and already includes the coupling. A point mass at zero
is allowed. The shell theorem is the electrostatic input. -/
def shells (μ : Measure ℝ≥0) (r : ℝ) : ℝ := -(∫ R, (max r (R : ℝ))⁻¹ ∂μ)

variable {r s a : ℝ}

theorem shell_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hr : 0 < r) :
    Integrable (fun R : ℝ≥0 => (max r (R : ℝ))⁻¹) μ := by
  apply (integrable_const (μ := μ) r⁻¹).mono'
  · exact (by fun_prop : Measurable (fun R : ℝ≥0 => (max r (R : ℝ))⁻¹)).aestronglyMeasurable
  filter_upwards with R
  have hp : 0 < max r (R : ℝ) := lt_of_lt_of_le hr (le_max_left _ _)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact inv_anti₀ hr (le_max_left _ _)

theorem shell_charge (μ : Measure ℝ≥0) (r : ℝ) :
    effective (shells μ) r = ∫ R, r / max r (R : ℝ) ∂μ := by
  simp only [effective, shells, neg_mul_neg, div_eq_mul_inv, integral_const_mul]

theorem one_shell_le (hr : 0 < r) (hs : r ≤ s) (R : ℝ) :
    r / max r R ≤ s / max s R := by
  have h := hr.trans_le hs
  rcases le_total R r with t | t
  · rw [max_eq_left t, max_eq_left (t.trans hs), div_self hr.ne', div_self h.ne']
  rw [max_eq_right t]
  rcases le_total s R with u | u
  · rw [max_eq_right u]
    exact div_le_div_of_nonneg_right hs (hr.trans_le t).le
  · rw [max_eq_left u, div_self h.ne']
    exact (div_le_one (hr.trans_le t)).mpr t

theorem one_shell_concave (R : ℝ≥0) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun r => r / max r (R : ℝ)) := by
  by_cases h : (R : ℝ) = 0
  · refine (concaveOn_const 1 (convex_Ioi _)).congr ?_
    intro r hr
    change 0 < r at hr
    change 1 = r / max r (R : ℝ)
    rw [h, max_eq_left hr.le, div_self hr.ne']
  have t := lt_of_le_of_ne (NNReal.coe_nonneg R) (Ne.symm h)
  have c := (concaveOn_const (1 : ℝ) (convex_Ioi (0 : ℝ) (𝕜 := ℝ))).inf
    ((concaveOn_id (convex_Ioi _)).smul (inv_nonneg.mpr t.le))
  refine c.congr ?_
  intro r hr
  change 0 < r at hr
  change min 1 ((R : ℝ)⁻¹ * r) = r / max r (R : ℝ)
  rw [mul_comm, ← div_eq_mul_inv]
  rcases le_total (R : ℝ) r with e | e
  · rw [max_eq_left e, div_self hr.ne', min_eq_left ((one_le_div t).mpr e)]
  · rw [max_eq_right e, min_eq_right ((div_le_one t).mpr e)]

/-- This covers point charges, shells and arbitrary positive mixtures, including
continuous distributions and distributions with atoms. -/
theorem spherical_source (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Source (shells μ) ∧ ConcaveOn ℝ (Ioi 0) (effective (shells μ)) := by
  have i (x : ℝ) (hx : 0 < x) :
      Integrable (fun R : ℝ≥0 => x / max x (R : ℝ)) μ := by
    simpa only [div_eq_mul_inv] using (shell_int μ hx).const_mul x
  refine ⟨⟨?_, ?_⟩, convex_Ioi _, ?_⟩
  · intro r hr s hs e
    rw [shells, shells, neg_le_neg_iff]
    apply integral_mono (shell_int μ hs) (shell_int μ hr)
    exact fun R => inv_anti₀ (lt_of_lt_of_le (mem_Ioi.mp hr) (le_max_left _ _))
      (max_le_max e le_rfl)
  · intro r hr s hs e
    change effective (shells μ) r ≤ effective (shells μ) s
    rw [shell_charge, shell_charge]
    exact integral_mono (i r hr) (i s hs) (fun R => one_shell_le hr e R)
  · intro r hr s hs u v hu hv e
    have ht : 0 < u • r + v • s := (convex_Ioi (0 : ℝ) (𝕜 := ℝ)) hr hs hu hv e
    rw [shell_charge, shell_charge, shell_charge, smul_eq_mul u (∫ R, r / max r (R : ℝ) ∂μ),
      smul_eq_mul v (∫ R, s / max s (R : ℝ) ∂μ), ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((i r hr).const_mul u) ((i s hs).const_mul v)]
    exact integral_mono (((i r hr).const_mul u).add ((i s hs).const_mul v)) (i _ ht)
      (fun R => (one_shell_concave R).2 hr hs hu hv e)

theorem point_concave (a : ℝ) : ConcaveOn ℝ (Ioi 0) (effective (point a)) := by
  refine (concaveOn_const a (convex_Ioi _)).congr ?_
  intro r hr
  change 0 < r at hr
  rw [effective, point]
  field_simp

/-- Smooth alternative to the shell description, via enclosed charge N = r² V'.
A nonnegative derivative of the enclosed charge gives concavity of -rV. -/
theorem charge_concave {V N n : ℝ → ℝ}
    (v : ∀ r, 0 < r → HasDerivAt V (N r / r ^ 2) r)
    (c : ∀ r, 0 < r → HasDerivAt N (n r) r) (p : ∀ r, 0 < r → 0 ≤ n r) :
    ConcaveOn ℝ (Ioi 0) (effective V) := by
  have d (r : ℝ) (hr : 0 < r) :
      HasDerivAt (effective V) (-V r - N r / r) r := by
    refine ((hasDerivAt_id' r).neg.mul (v r hr)).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    ring
  have dd (r : ℝ) (hr : 0 < r) :
      HasDerivAt (deriv (effective V)) (-(n r / r)) r := by
    have e : deriv (effective V) =ᶠ[𝓝 r] fun s => -V s - N s / s := by
      filter_upwards [lt_mem_nhds hr] with s hs
      exact (d s hs).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    refine ((v r hr).neg.sub ((c r hr).fun_div (hasDerivAt_id' r) hr.ne')).congr_deriv ?_
    field_simp
    ring
  apply concaveOn_of_deriv2_nonpos' (convex_Ioi (0 : ℝ))
    (fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (dd r hr).differentiableAt.differentiableWithinAt)
  intro r hr
  change deriv (deriv (effective V)) r ≤ 0
  rw [(dd r hr).deriv]
  exact neg_nonpos.mpr (div_nonneg (p r hr) (mem_Ioi.mp hr).le)

theorem Diffuse.concave {k : ℝ} (hk : 0 < k) (hu : k < 1) :
    ConcaveOn ℝ (Ioi 0) (effective (Diffuse.potential k)) := by
  apply charge_concave (fun _ hr => Diffuse.potential_deriv hk hr)
    (fun r _ => Diffuse.charge_deriv hk r)
  intro r hr
  have : 0 < 1 - k ^ 2 := by nlinarith
  have := Diffuse.den_pos hk r
  positivity

end Zitter.BoundElectron
