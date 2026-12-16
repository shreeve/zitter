/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CircleMode

/-!
# Exact reduction of a product mode

A chiral factor exp(I θ/2) absorbs the fifth momentum if
M=m cos θ and k=m sin θ. For the chosen horizontal lift,
the four-dimensional electric charge is κk.
-/

noncomputable section
namespace Zitter.MassScale
open CliffordAlgebra Real

variable {θ k m M κ : ℝ} {A : Spacetime → Spacetime} {ψ : Spacetime → STA}

private theorem phase_cancel (t r : ℝ) (X Y : STA) :
    expI t * X * rotor r = expI t * Y * rotor r ↔ X = Y := by
  constructor
  · intro h
    have e := congrArg (fun z => expI (-t) * z * reverse (rotor r)) h
    simp only [mul_assoc, rotor_mul_reverse, mul_one] at e
    simpa only [← mul_assoc, expI_mul,
      neg_add_cancel, expI_zero, one_mul] using e
  · rintro rfl
    rfl

private theorem circle_mass_term (X : STA) (r : ℝ) (hc : M = m * cos θ) (hs : k = m * sin θ) :
    M • (expI (θ / 2) * X * rotor r * γ 0) -
      I * (k • (expI (θ / 2) * X * rotor r)) * γ 0 =
    expI (-(θ / 2)) * (m • (X * γ 0)) * rotor r := by
  have he : M • (1 : STA) - k • I = m • expI (-θ) := by
    simp only [hc, hs, expI, cos_neg, sin_neg, smul_add, smul_smul, neg_smul, smul_neg,
      sub_eq_add_neg]
  calc
    _ = (M • (1 : STA) - k • I) * expI (θ / 2) * (X * γ 0) * rotor r := by
      simp only [sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc, rotor_comm_γ0]
    _ = _ := by
      rw [he, smul_mul_assoc, expI_mul, show -θ + θ / 2 = -(θ / 2) by ring,
        smul_mul_assoc, mul_smul_comm]

private theorem circle_operator (D : Fin 4 → STA) (X : STA) (a : Spacetime)
    (κ r : ℝ) (hc : M = m * cos θ) (hs : k = m * sin θ) :
    let U := expI (θ / 2) * X * rotor r
    let E := (-k) • (U * B)
    ((∑ μ, γup μ * (expI (θ / 2) * D μ * rotor r)) * B -
      κ • (vec a * (E * B)) + I * (E * B) * γ 0 = M • (U * γ 0)) ↔
    (∑ μ, γup μ * D μ) * B - (κ * k) • (vec a * X) = m • (X * γ 0) := by
  intro U E
  have hE : E * B = k • U := by
    unfold E
    rw [smul_mul_assoc, mul_assoc, B_mul_B, mul_neg, mul_one, neg_smul, smul_neg, neg_neg]
  have hd : (∑ μ, γup μ * (expI (θ / 2) * D μ * rotor r)) * B =
      expI (-(θ / 2)) * ((∑ μ, γup μ * D μ) * B) * rotor r := by
    have hγ (μ : Fin 4) : γup μ * expI (θ / 2) = expI (-(θ / 2)) * γup μ := by
      unfold γup γ
      rw [smul_mul_assoc, vec_mul_expI, mul_smul_comm]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    rw [← mul_assoc (γup μ), ← mul_assoc (γup μ), hγ]
    simp only [mul_assoc, rotor_comm_B]
  have ha : κ • (vec a * (k • U)) =
      expI (-(θ / 2)) * ((κ * k) • (vec a * X)) * rotor r := by
    unfold U
    rw [mul_smul_comm, smul_smul, ← mul_assoc, ← mul_assoc, vec_mul_expI]
    simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
  rw [hE, hd, ha, ← eq_sub_iff_add_eq]
  unfold U
  rw [circle_mass_term X r hc hs, ← sub_mul, ← mul_sub, phase_cancel]

/-- Reduction in both directions for arbitrary spacetime dependence
and arbitrary background potential. Mass and charge are tied to
the same extra momentum k. The derivative in y is checked. -/
theorem circleMode_iff (hc : M = m * cos θ) (hs : k = m * sin θ) :
    ProductDirac M κ A (circleMode θ k ψ) ↔ DiracHestenesA m 1 (κ * k) A ψ := by
  let C := expI (θ / 2)
  let V := expI (-(θ / 2))
  have hv : V * C = 1 := by simp [V, C, expI_mul, expI_zero]
  have hc' : C * V = 1 := by simp [V, C, expI_mul, expI_zero]
  have h0 (x : Spacetime) : circleMode θ k ψ 0 x = C * ψ x := by
    simp [circleMode, C, rotor_zero]
  constructor
  · rintro ⟨he, h⟩
    constructor
    · intro x
      have hx := mul_mem (expI_mem_even (-(θ / 2))) (he 0 x)
      change V * circleMode θ k ψ 0 x ∈ even Q at hx
      rwa [h0, ← mul_assoc, hv, one_mul] at hx
    · intro x
      obtain ⟨D, E, hd, hy, hop⟩ := h 0 x
      let G (μ : Fin 4) := V * D μ
      refine ⟨G, ?_, ?_⟩
      · intro μ
        have hh := circleMode_partial (hd μ) V 1
        simpa only [h0, mul_one, ← mul_assoc, hv, one_mul, G] using hh
      · rw [one_smul]
        apply (circle_operator G (ψ x) (A x) κ (2 * k * 0) hc hs).mp
        rw [hy.unique (circleMode_dy θ k ψ x 0)] at hop
        have eg (μ : Fin 4) : C * G μ = D μ := by
          unfold G
          rw [← mul_assoc, hc', one_mul]
        change (∑ μ, γup μ * (C * G μ * rotor (2 * k * 0))) * B - _ + _ = _
        simp only [eg, mul_zero, rotor_zero, mul_one]
        simpa only [h0] using hop
  · rintro ⟨he, h⟩
    constructor
    · exact fun y x => mul_mem (mul_mem (expI_mem_even _) (he x)) (rotor_mem_even _)
    · intro y x
      obtain ⟨D, hd, hop⟩ := h x
      refine ⟨fun μ => C * D μ * rotor (2 * k * y), _, fun μ =>
        circleMode_partial (hd μ) _ _, circleMode_dy θ k ψ x y, ?_⟩
      exact (circle_operator D (ψ x) (A x) κ (2 * k * y) hc hs).mpr (by rwa [one_smul] at hop)

/-- The lifted rest wave at the effective mass solves the equation,
whereas doubling its energy fails at fixed momentum around the circle. -/
theorem circleMode_test (κ : ℝ) (hm : 0 < m)
    (hc : M = m * cos θ) (hs : k = m * sin θ) :
    ProductDirac M κ (fun _ => 0)
      (circleMode θ k (planeWave 1 (m • basis 0) 1)) ∧
    ¬ ProductDirac M κ (fun _ => 0)
      (circleMode θ k (planeWave 1 ((2 * m) • basis 0) 1)) := by
  rw [circleMode_iff hc hs, circleMode_iff hc hs, diracHestenesA_zero, diracHestenesA_zero]
  exact ⟨restFrame_solution one_ne_zero, wrongEnergy_not_solution hm one_ne_zero⟩

end Zitter.MassScale
