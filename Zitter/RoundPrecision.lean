/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundGap

/-!
# Precision needed for a single snapshot

The same four numbers cannot be consistent with a constant
speed and the second round strength unless some reading can
be wrong by at least √2/8. The endpoint ambiguity occurs for
two actual normalized waves with the same mass and density.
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

/-- One record at the four locations, using the unit field length. -/
def fourSpeeds (ψ : Spinor) (s : ℝ) (i : Fin 4) : ℝ :=
  let y : Space := ![0, balancePoint, quadraturePoint, ![1, 0, 0]] i
  hopfSpeed (ψ (slice s y)) (slice s y)

theorem scatter_precision (h : 1 / 2 ≤ probeScatter ψ t)
    {c ε : ℝ} {data : Fin 4 → ℝ}
    (u : ∀ i, |data i - c| ≤ ε)
    (v : ∀ i, |data i - fourSpeeds ψ t i| ≤ ε) :
    √2/8 ≤ ε := by
  have d (i : Fin 4) : (fourSpeeds ψ t i - c) ^ 2 ≤ (2 * ε)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [two_mul]
    apply le_trans (abs_sub_le _ (data i) _)
    rw [abs_sub_comm _ (data i)]
    exact add_le_add (v i) (u i)
  have b : 1/2 ≤ (fourSpeeds ψ t 0 - c) ^ 2 + (fourSpeeds ψ t 1 - c) ^ 2 +
      (fourSpeeds ψ t 2 - c) ^ 2 + (fourSpeeds ψ t 3 - c) ^ 2 :=
    h.trans (scatter_distance ψ t c)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8), sqrt_le_iff]
  exact ⟨mul_nonneg ((abs_nonneg _).trans (u 0)) (by norm_num), by
    linarith [d 0, d 1, d 2, d 3]⟩

theorem round_precision (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    {c ε : ℝ} {data : Fin 4 → ℝ}
    (u : ∀ i, |data i - c| ≤ ε)
    (v : ∀ i, |data i - fourSpeeds ψ t i| ≤ ε) :
    √2/8 ≤ ε := by
  rcases round_scatter eq hψ zero charge shell t with a|b
  · linarith [a.1]
  exact scatter_precision b.2.1 u v

theorem fourSpeeds_five :
    fourSpeeds (rotatedPair 1 0) (π/8) = ![0, -(√2/2), -(√2/2), 0] := by
  have h := rotatedPair_one_origin 0 (π/8)
  have g := rotatedPair_one_quadrature 0 (π/8)
  have b := rotatedPair_at_balance 1 0 (π/8)
  have k := unitary_velocity_field (unitary_rotation 0) 1
  have z : fourSpeeds (rotatedPair 1 0) (π/8) 3 =
      -hopfSpeed (rotatedPair 1 0 (slice (π/8) 0)) (slice (π/8) 0) := by
    change hopfSpeed (rotatedPair 1 0 (slice (π/8) ![1, 0, 0])) (slice (π/8) ![1, 0, 0]) = _
    rw [rotatedPair, k, k, hopfBloch_opposite, inner_neg_right]
    rfl
  have p : 2*(π/8) = π/4 := by ring
  norm_num [p, sin_pi_div_four, cos_pi_div_four] at h g b
  rw [h, neg_zero] at z
  funext i
  fin_cases i
  · exact h
  · exact b
  · exact g
  exact z

theorem fourSpeeds_three (hq : q ≠ 0) :
    ∃ χ : Spinor, ContDiff ℝ 2 χ ∧ DiracMatrixA 1 1 q (hopfPotential q 3) χ ∧
      (∀ x, spatialAction q (hopfPotential q 3) χ x = 0) ∧
      (∀ t, chargeAt χ t = 1) ∧
      (∀ x, waveCurrent (χ x) 0 = waveCurrent (rotatedPair 1 0 x) 0) ∧
      (∀ i, fourSpeeds χ (π/8) i = -(√2/4)) := by
  let a := sin (π/12) / π
  let b := cos (π/12) / π
  have k : ‖(a:ℂ)‖^2 + ‖(b:ℂ)‖^2 = (π^2)⁻¹ := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, div_pow, div_pow, ← add_div, sin_sq_add_cos_sq, one_div]
  have d : 2 * a * b = (π^2)⁻¹ / 2 := by
    have e := sin_two_mul (π/12)
    rw [show 2*(π/12) = π/6 by ring, sin_pi_div_six] at e
    unfold a b
    field_simp
    linarith
  rw [(hopfPotential_examples q).2]
  refine ⟨lossWave 1 a b, lossWave_smooth _ _ _, loss_dirac hq _ _ _, loss_zero_mode hq _ _ _,
    fun t => ?_, fun x => ?_, fun i => ?_⟩
  · rw [loss_charge, k, inv_mul_cancel₀ (pow_ne_zero _ pi_pos.ne')]
  · rw [loss_density, k, rotatedPair_density, lossClock_density]
  have h := k.trans_ne (inv_ne_zero (pow_ne_zero _ pi_pos.ne'))
  unfold fourSpeeds
  dsimp only
  rw [lossWave_speed h, k, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, show 2*1*(π/8) = π/4 by ring, cos_pi_div_four]
  apply (div_eq_iff (inv_ne_zero (pow_ne_zero _ pi_pos.ne'))).mpr
  linear_combination -(√2/2) * d

theorem round_precision_attained (hq : q ≠ 0) :
    ∃ (χ : Spinor) (data : Fin 4 → ℝ),
      ContDiff ℝ 2 χ ∧ DiracMatrixA 1 1 q (hopfPotential q 3) χ ∧
      (∀ x, spatialAction q (hopfPotential q 3) χ x = 0) ∧
      (∀ t, chargeAt χ t = 1) ∧
      (∀ x, waveCurrent (χ x) 0 = waveCurrent (rotatedPair 1 0 x) 0) ∧
      (∀ i, |data i - fourSpeeds χ (π/8) i| = √2/8) ∧
      (∀ i, |data i - fourSpeeds (rotatedPair 1 0) (π/8) i| = √2/8) := by
  obtain ⟨χ,h,e,z,c,d,b⟩ := fourSpeeds_three hq
  refine ⟨χ, ![-(√2/8), -(3*√2/8), -(3*√2/8), -(√2/8)], h,e,z,c,d, ?_, ?_⟩
  · intro i
    rw [b]
    have l : |-(√2/8) - -(√2/4)| = √2/8 := (abs_eq (by positivity)).mpr (.inl (by ring))
    have r : |-(3*√2/8) - -(√2/4)| = √2/8 := (abs_eq (by positivity)).mpr (.inr (by ring))
    fin_cases i <;> first | exact l | exact r
  intro i
  rw [fourSpeeds_five]
  have l : |-(√2/8) - 0| = √2/8 := (abs_eq (by positivity)).mpr (.inr (by ring))
  have r : |-(3*√2/8) - -(√2/2)| = √2/8 := (abs_eq (by positivity)).mpr (.inl (by ring))
  fin_cases i <;> first | exact l | exact r

end Zitter.SelfField
