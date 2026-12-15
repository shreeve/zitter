/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StopChord

/-!
# Comparing a Hopf circle to the proposed zitter circle

Equality between the geometric radius and 1/(2m) is an extra
condition. In this case the angle traversed from a lightlike
event to rest is exactly one radian. The entire motion stays
within the corresponding chord of the starting point.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

variable {σ γ : ℝ → Spacetime} {s : ℝ}

theorem hopf_matched_chord (hm : 0 < m) (matchRadius : ‖hopfU x‖ = 2 * m) (s : ℝ) :
    hopfChord x (s/(2*m)) = |sin (s/2)|/m := by
  have h : hopfU x ≠ 0 := norm_pos_iff.mp (by rw [matchRadius]; positivity)
  simp only [hopfChord, ite_eq_right h, matchRadius, mul_div_cancel₀ _
    (by positivity : 2*m ≠ 0)]
  field_simp

private theorem half_sine_bound (k : ℝ) (v : |k| ≤ 1 / 2) : |sin k| ≤ sin (1/2) := by
  have g : |sin k| = sin |k| := by
    have p : 0 ≤ sin |k| := sin_nonneg_of_mem_Icc ⟨abs_nonneg _,by linarith [pi_gt_three]⟩
    rcases le_total 0 k with i|i
    · rw [abs_of_nonneg i] at p ⊢
      exact abs_of_nonneg p
    rw [abs_of_nonpos i, sin_neg] at p ⊢
    exact abs_of_nonpos (neg_nonneg.mp p)
  rw [g]
  exact strictMonoOn_sin.monotoneOn ⟨by linarith [abs_nonneg k, pi_pos],by linarith [pi_gt_three]⟩
    ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩ v

private theorem matched_chord_le (hm : 0 < m) (h : ‖hopfU x‖ = 2 * m) (t : ℝ) :
    hopfChord x (sin t / (2*m)) ≤ hopfChord x (1 / (2*m)) := by
  rw [hopf_matched_chord hm h, hopf_matched_chord hm h,
    abs_of_pos (sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1/2) (by linarith [pi_gt_three]))]
  apply div_le_div_of_nonneg_right _ hm.le
  apply half_sine_bound
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by norm_num)

theorem hopf_matched_radius (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) (stop : FirstStop γ s r)
    (matchRadius : ‖hopfU (γ s)‖ = 2 * m) :
    ‖hopfU (γ s)‖ * pathTravel γ s r = 1 ∧
    spatialSeparation (γ s) (γ r) = sin (1/2) / m ∧
    (∀ u, spatialSeparation (γ s) (γ u) ≤ spatialSeparation (γ s) (γ r)) ∧
    spatialSeparation (γ s) (γ r) < 1 / (2*m) := by
  have a : 0 < sin (1/2) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith only [pi_gt_three])
  have b := hopf_stop_chord hm eq hψ zero charge path light stop
  have h : hopfU (γ s) ≠ 0 := norm_pos_iff.mp (by rw [matchRadius]; positivity)
  have d : 0 < 1 / (2*m) := by positivity
  refine ⟨?_,?_,fun u => ?_,lt_of_eq_of_lt b ((hopfChord_strict h d.ne').trans_eq (abs_of_pos d))⟩
  · rw [matchRadius, cosine_stop_travel hm (hopf_light_path eq hψ zero charge path light) stop,
      mul_div_cancel₀ _ (by positivity : 2*m ≠ 0)]
  · rw [b, hopf_matched_chord hm matchRadius, abs_of_pos a]
  have w := hopf_light_displacement hm.ne' eq hψ zero charge path light (u-s)
  rw [add_sub_cancel] at w
  rw [w,b]
  exact matched_chord_le hm matchRadius _

theorem hopf_no_zitterPos (hm : m ≠ 0) {ω : ℝ} (hω : ω ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (s : ℝ) :
    ¬∀ᶠ r in 𝓝 s, CurrentStep ψ (zitterPos ω) r := by
  intro path
  apply hopf_no_null_interval hm eq hψ zero charge path
  filter_upwards [path] with r h
  have e := (hasDerivAt_zitterPos hω r).unique h.2.2
  have a := Q_zitterVel ω r
  rw [e, currentRate, QuadraticMap.map_smul, smul_eq_mul] at a
  exact (mul_eq_zero.mp a).resolve_left (by have := h.2.1; positivity)

end Zitter.SelfField
