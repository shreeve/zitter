/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SelfField
import Zitter.CoulombBounds

/-!
# Size and current of a stationary Maxwell–Dirac profile at electron coupling

The unit of length is r₀ = 1/(2m). The same estimates apply to every centre,
irrespective of symmetry. All Coulomb and integration-by-parts inputs are explicit.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle PositiveRing MeasureTheory
open scoped RealInnerProductSpace

variable {H X E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ψ b t v : H} {m g ω : ℝ}

/-- Jensen and Fierz give a speed estimate for either sign of the
integrated scalar density, without using a frequency decomposition. -/
theorem speed_defect (μ : Measure X) [IsProbabilityMeasure μ] (u : X → Fin 4 → ℂ)
    {S : ℝ} (hu : ∀ᵐ x ∂μ, waveCurrent (u x) 0 = 1)
    (hs : Integrable (fun x => scalarDensity (u x)) μ)
    (hj : Integrable (fun x => spatialSq (u x)) μ)
    (hS : (∫ x, scalarDensity (u x) ∂μ) = S) :
    (∫ x, spatialSq (u x) ∂μ) ≤ 1 - S^2 := by
  have e := integral_mono_ae (hj.add (hs.const_mul (2*S)))
      (integrable_const (1 + S^2)) (by
    filter_upwards [hu] with x hx
    change spatialSq (u x) + 2*S*scalarDensity (u x) ≤ 1 + S^2
    have h := current_square (u x)
    rw [Q_apply, hx] at h
    unfold spatialSq
    dsimp only
    nlinarith [sq_nonneg (scalarDensity (u x) - S),
      sq_nonneg (2 * (star (u x 0) * u x 2 + star (u x 1) * u x 3).im)])
  simp only [Pi.add_apply] at e
  rw [integral_add hj (hs.const_mul _), integral_const_mul, hS, integral_const,
    probReal_univ, one_smul] at e
  linarith

/-- Use the Fierz identity on columns normalized pointwise with respect to
the probability law μ. The scalar moment is the integrated β expectation.
The resulting limit on mean squared speed allows fast local currents. -/
theorem Balance.electron_speed (d : Balance ψ b t v m g ω) (hm : 0 < m)
    (h0 : 0 ≤ g) (hg : g ≤ 1 / 137)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2)
    (μ : Measure X) [IsProbabilityMeasure μ] (u : X → Fin 4 → ℂ)
    (hu : ∀ᵐ x ∂μ, waveCurrent (u x) 0 = 1)
    (hs : Integrable (fun x => scalarDensity (u x)) μ)
    (hj : Integrable (fun x => spatialSq (u x)) μ)
    (hS : (∫ x, scalarDensity (u x) ∂μ) = ⟪ψ, b⟫) :
    (∫ x, spatialSq (u x) ∂μ) < 1 / 140000 := by
  exact (speed_defect μ u hu hs hj hS).trans_lt (d.electron_bounds hm h0 hg pair).2.1

/-- In units r₀ the squared rms radius exceeds 1,312,200. The only extra
inputs are the density gradient bound and integration by parts against r.
No assertion of a finite second moment is needed in the ball theorem below. -/
theorem Balance.electron_spread (d : Balance ψ b t v m g ω) (hm : 0 < m)
    (h0 : 0 ≤ g) (hg : g ≤ 1 / 137)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2)
    (μ : Measure X) (r w : X → E) {R : ℝ}
    (hi : Integrable (fun x => ⟪r x, w x⟫) μ)
    (hr : Integrable (fun x => ‖r x‖ ^ 2) μ)
    (hw : Integrable (fun x => ‖w x‖ ^ 2) μ)
    (hR : (∫ x, ‖r x‖ ^ 2 ∂μ) = R ^ 2) (hP : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ ‖t‖ ^ 2)
    (radialIBP : (∫ x, ⟪r x, w x⟫ ∂μ) = -3 / 2) :
    1312200 < (2*m*R)^2 := by
  have h := spread_bound μ r w hi hr hw hR hP radialIBP
  have e : R ≠ 0 := by intro e; rw [e] at h; norm_num at h
  linarith [mul_lt_mul_of_pos_right (d.electron_bounds hm h0 hg pair).1 (sq_pos_of_ne_zero e)]

/-- At any positive radius R the fraction of the charge in a ball is less
than (R/r₀)² / 1,166,400. This needs neither a centre of mass nor a finite
second moment. The input ballIBP is the weak density identity at this centre. -/
theorem Balance.electron_ball (d : Balance ψ b t v m g ω) (hm : 0 < m)
    (h0 : 0 ≤ g) (hg : g ≤ 1 / 137)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2)
    (μ : Measure X) [IsProbabilityMeasure μ] (r w : X → E)
    {R : ℝ} (hR : 0 < R) (hB : MeasurableSet {x | ‖r x‖ < R})
    (hw : Integrable (fun x => ‖w x‖ ^ 2) μ)
    (hP : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ ‖t‖ ^ 2)
    (hd : Integrable (fun x => ballDiv R (r x)) μ)
    (hi : Integrable (fun x => ⟪ballField R (r x), w x⟫) μ)
    (ballIBP : (∫ x, ballDiv R (r x) ∂μ) =
      -2 * ∫ x, ⟪ballField R (r x), w x⟫ ∂μ) :
    μ.real {x | ‖r x‖ < R} < (2*m*R)^2 / 1166400 := by
  have h := ball_mass μ r w hR hB hw hP hd hi ballIBP
  linarith [mul_lt_mul_of_pos_right (d.electron_bounds hm h0 hg pair).1 (sq_pos_of_pos hR)]

end Zitter.SelfField
