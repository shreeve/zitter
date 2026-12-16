/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Takabayasi

/-!
# One extra spatial derivative in the real spacetime algebra

Four Clifford generators act on even amplitudes by ψ ↦ γμ ψ γ₀.
Left multiplication by I anticommutes with them and also squares to
minus the identity. Use this representation for a product direction.
The horizontal derivative ∂μ − κ Aμ ∂y is an explicit choice here.
A Levi-Civita spin connection on a curved bundle is not assumed.
-/

noncomputable section
namespace Zitter.MassScale
open CliffordAlgebra Real

variable {θ k m M κ : ℝ} {A : Spacetime → Spacetime} {ψ : Spacetime → STA}

/-- Product Dirac operator on the covering space in units ℏ = c = 1.
The equation is written after right multiplication by γ₀. Periodicity
in the extra coordinate y is a separate boundary condition. -/
def ProductDirac (M κ : ℝ) (A : Spacetime → Spacetime)
    (Ψ : ℝ → Spacetime → STA) : Prop :=
  (∀ y x, Ψ y x ∈ even Q) ∧ ∀ y x, ∃ (D : Fin 4 → STA) (E : STA),
    (∀ μ, HasPartial (Ψ y) μ x (D μ)) ∧ HasDerivAt (fun t => Ψ t x) E y ∧
    (∑ μ, γup μ * D μ) * B - κ • (vec (A x) * (E * B)) + I * (E * B) * γ 0 =
      M • (Ψ y x * γ 0)

/-- A constant chiral angle and one Fourier wave in the extra coordinate. -/
def circleMode (θ k : ℝ) (ψ : Spacetime → STA) (y : ℝ) (x : Spacetime) : STA :=
  expI (θ / 2) * ψ x * rotor (2 * k * y)

theorem extra_clifford (p : Spacetime) (X : STA) :
    I * (I * X) = -X ∧
    vec p * (I * X) * γ 0 = -(I * (vec p * X * γ 0)) := by
  constructor
  · rw [← mul_assoc, I_mul_I, neg_one_mul]
  · rw [← mul_assoc, vec_mul_I, neg_mul, neg_mul]
    simp only [mul_assoc]

theorem circle_dispersion (M k : ℝ) {m : ℝ} (hm : 0 < m) :
    M ^ 2 + k ^ 2 = m ^ 2 ↔ ∃ θ : ℝ, M = m * cos θ ∧ k = m * sin θ := by
  constructor
  · intro h
    obtain ⟨θ, hc, hs⟩ := exists_angle (u := M / m) (v := k / m) (by
      rw [div_pow, div_pow, ← add_div, h, div_self (by positivity)])
    exact ⟨θ, by rw [hc]; field_simp, by rw [hs]; field_simp⟩
  · rintro ⟨θ, rfl, rfl⟩
    linear_combination m ^ 2 * sin_sq_add_cos_sq θ

theorem circleMode_dy (θ k : ℝ) (ψ : Spacetime → STA) (x : Spacetime) (y : ℝ) :
    HasDerivAt (fun t => circleMode θ k ψ t x) ((-k) • (circleMode θ k ψ y x * B)) y := by
  have h := HasDerivAt.sta_mul (hasDerivAt_const y (expI (θ / 2) * ψ x))
    (hasDerivAt_rotor_lin (2 * k) y)
  simpa only [circleMode, zero_mul, add_zero, mul_smul_comm, mul_assoc,
    show (2 * k) / 2 = k by ring] using h

theorem circleMode_partial {D : STA} {μ : Fin 4} {x : Spacetime}
    (h : HasPartial ψ μ x D) (V R : STA) :
    HasPartial (fun z => V * ψ z * R) μ x (V * D * R) := by
  apply hasPartial_iff.mpr
  have hd := HasDerivAt.sta_mul (HasDerivAt.sta_mul (hasDerivAt_const (0 : ℝ) V)
    (hasPartial_iff.mp h)) (hasDerivAt_const (0 : ℝ) R)
  simpa only [zero_mul, zero_add, mul_zero, add_zero] using hd

/-- The right phase fixes γ₀ and γ₃. The lifted and original
spinors have the same current and spin axis. -/
theorem circleMode_current {x : Spacetime} (hx : ψ x ∈ even Q) (θ k y : ℝ)
    (i : Fin 4) (hi : i = 0 ∨ i = 3) :
    circleMode θ k ψ y x * γ i * reverse (circleMode θ k ψ y x) =
      ψ x * γ i * reverse (ψ x) := by
  let C := expI (θ / 2)
  let U := rotor (2 * k * y)
  have hu : U * γ i * reverse U = γ i := by
    rcases hi with rfl | rfl
    · exact rotor_γ0 _
    · exact rotor_γ3 _
  have hs : C * γ i * C = γ i := by
    change C * vec (basis i) * C = vec (basis i)
    unfold C
    rw [mul_assoc, vec_mul_expI, ← mul_assoc, expI_mul, add_neg_cancel, expI_zero, one_mul]
  have h1 : C * ψ x = ψ x * C := (commute_expI_even _ hx).eq
  have h2 : reverse (ψ x) * C = C * reverse (ψ x) :=
    (commute_expI_even _ (reverse_mem_even hx)).symm.eq
  unfold circleMode
  rw [reverse.map_mul, reverse.map_mul, reverse_expI]
  change C * ψ x * U * γ i * (reverse U * (reverse (ψ x) * C)) = _
  rw [h1, h2]
  calc
    _ = ψ x * (C * (U * γ i * reverse U) * C) * reverse (ψ x) := by simp only [mul_assoc]
    _ = _ := by rw [hu, hs]

end Zitter.MassScale
