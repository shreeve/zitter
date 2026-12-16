/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HadronAccuracy
import Zitter.HadronSpectrum
import Zitter.HadronSharp

/-!
# A reproducible electron HVP test

External numerical inputs: Charles, Greynat and de Rafael (2018), Table II
(KNT moments in units 10⁻³), the 2022 CODATA electron mass, the 2024 PDG
charged pion mass, and the central 2020 rubidium recoil inverse coupling.
The decimal benchmark freezes the masses and coupling. The box varies
each moment by one quoted error. It carries no joint confidence level.
-/

noncomputable section
namespace Zitter.Hadronic
open Set Real MeasureTheory

/-- The scale b = m_e²/(4 m_π²), with masses in MeV. -/
def electronB : ℝ := (0.51099895069 / (2 * 139.57039))^2

/-- Overall scale multiplying M₀ times the normalized expectation, in 10⁻¹². -/
def electronScale : ℝ := 10^12 * ((1/137.035999206)*electronB/(3*π))

theorem electronB_pos : 0 < electronB := by norm_num [electronB]

theorem scale_range : electronScale ∈ Icc (2594.70293459 : ℝ) 2594.70293461 := by
  unfold electronScale electronB
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [pi_lt_d20]
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [pi_gt_d20]

variable {M₀ M₁ M₂ : ℝ}

/-- This whole box lies inside the region of the shape theorem. -/
theorem input_region (h0 : M₀ ∈ Icc (0.000715 : ℝ) 0.0007202)
    (h1 : M₁ ∈ Icc (0.00011581 : ℝ) 0.00011707)
    (h2 : M₂ ∈ Icc (0.00003012 : ℝ) 0.00003070) :
    electronB*M₁/M₀ ∈ Icc (0.000000538 : ℝ) 0.000000549 ∧
      electronB*M₂/M₁ ∈ Icc (0.000000862 : ℝ) 0.00000089 := by
  have p : 0 < M₀ := by linarith [h0.1]
  have q : 0 < M₁ := by linarith [h1.1]
  unfold electronB
  refine ⟨⟨(le_div_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_⟩,
    ⟨(le_div_iff₀ q).mpr ?_,(div_le_iff₀ q).mpr ?_⟩⟩ <;>
    linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]

/-- Every input triple in the box is feasible for some positive spectrum,
including when none of the spectral masses is zero or infinite. -/
theorem input_feasible (h0 : M₀ ∈ Icc (0.000715 : ℝ) 0.0007202)
    (h1 : M₁ ∈ Icc (0.00011581 : ℝ) 0.00011707)
    (h2 : M₂ ∈ Icc (0.00003012 : ℝ) 0.00003070) :
    (responses (electronB*M₁/M₀) (electronB*M₂/M₁)).Nonempty := by
  obtain ⟨ha,hc⟩ := input_region h0 h1 h2
  have l : 0 < electronB*M₁/M₀ := by linarith [ha.1]
  have r : electronB*M₁/M₀ < electronB*M₂/M₁ := by linarith [ha.2,hc.1]
  obtain ⟨ν,hν,h,_⟩ := upper_attained l r.le
  apply Set.Nonempty.of_closure
  rw [sharp_interval l r]
  exact ⟨_,three_moments h⟩

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {x : X → ℝ}

/-- Per-triple enclosure of the dispersive prediction. No additional
unknown spectral quantities enter these endpoints. -/
theorem electron_hvp (meas : Measurable x) (pos : ∀ᵐ t ∂ν, 0 < x t)
    (h0 : M₀ ∈ Icc (0.000715 : ℝ) 0.0007202)
    (h1 : M₁ ∈ Icc (0.00011581 : ℝ) 0.00011707)
    (h2 : M₂ ∈ Icc (0.00003012 : ℝ) 0.00003070)
    (e0 : (∫ t, x t ∂ν) = M₀) (e1 : (∫ t, x t ^ 2 ∂ν) = M₁)
    (e2 : (∫ t, x t ^ 3 ∂ν) = M₂) :
    10^12 * dispersive ν x (1/137.035999206) electronB ∈
      Icc (electronScale*(M₀-37.071*electronB*M₁))
          (electronScale*(M₀-35.51*electronB*M₁)) := by
  have p : 0 < M₀ := by linarith [h0.1]
  obtain ⟨μ,hμ,h,_,_,e⟩ := spectrum_reduction meas pos p (by linarith [h1.1] : 0 < M₁)
    (by linarith [h2.1] : 0 < M₂) e0 e1 e2 electronB_pos
  obtain ⟨ha,hc⟩ := input_region h0 h1 h2
  obtain ⟨l,r⟩ := electron_window h ha hc.2
  have s : 0 < electronScale := by linarith [scale_range.1]
  have eq (k : ℝ) : M₀ - k*electronB*M₁ = M₀ * (1 - k*(electronB*M₁/M₀)) := by
    field_simp
  rw [e, show (10 : ℝ)^12 * ((1/137.035999206)*electronB*M₀/(3*π) * ∫ y, weight y ∂μ) =
    electronScale * (M₀ * ∫ y, weight y ∂μ) by unfold electronScale; ring, eq, eq 35.51]
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l p.le) s.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r p.le) s.le⟩

/-- Central values as exact decimals. Conditional width under one ppm. -/
theorem electron_central (meas : Measurable x) (pos : ∀ᵐ t ∂ν, 0 < x t)
    (e0 : (∫ t, x t ∂ν) = 0.0007176) (e1 : (∫ t, x t ^ 2 ∂ν) = 0.00011644)
    (e2 : (∫ t, x t ^ 3 ∂ν) = 0.00003041) :
    10^12 * dispersive ν x (1/137.035999206) electronB ∈ Icc 1.8619212 1.8619229 := by
  obtain ⟨l,r⟩ := electron_hvp meas pos (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by norm_num [mem_Icc]) e0 e1 e2
  unfold electronB at l r ⊢
  constructor <;> linarith [scale_range.1,scale_range.2]

/-- Sensitivity to the quoted one-error box. This interval is much
wider than the residual uncertainty about the spectral shape. -/
theorem electron_box (meas : Measurable x) (pos : ∀ᵐ t ∂ν, 0 < x t)
    (h0 : (∫ t, x t ∂ν) ∈ Icc (0.000715 : ℝ) 0.0007202)
    (h1 : (∫ t, x t ^ 2 ∂ν) ∈ Icc (0.00011581 : ℝ) 0.00011707)
    (h2 : (∫ t, x t ^ 3 ∂ν) ∈ Icc (0.00003012 : ℝ) 0.00003070) :
    10^12 * dispersive ν x (1/137.035999206) electronB ∈ Icc 1.85517 1.86867 := by
  obtain ⟨l,r⟩ := electron_hvp meas pos h0 h1 h2 rfl rfl rfl
  have s : 0 ≤ electronScale := by linarith [scale_range.1]
  constructor
  · refine le_trans ?_ l
    refine le_trans (b := electronScale*(0.000715 - 37.071*electronB*0.00011707)) ?_ ?_
    · unfold electronB; linarith [scale_range.1]
    apply mul_le_mul_of_nonneg_left _ s
    unfold electronB
    linarith [h0.1,h1.2]
  · refine le_trans r ?_
    refine le_trans (b := electronScale*(0.0007202 - 35.51*electronB*0.00011581)) ?_ ?_
    · apply mul_le_mul_of_nonneg_left _ s
      unfold electronB
      linarith [h0.2,h1.1]
    unfold electronB
    linarith [scale_range.2]

end Zitter.Hadronic
