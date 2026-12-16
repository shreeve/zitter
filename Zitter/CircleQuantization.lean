/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CircleReduction

/-!
# Periodic or twisted boundary data

Use a field on the covering line and prescribe its phase under a
translation by the circumference. One nonzero amplitude suffices
for necessity, even for a zero divisor in the spacetime algebra.
-/

noncomputable section
namespace Zitter.MassScale
open CliffordAlgebra Real

private theorem rotor_fixes {X : STA} (hx : X ≠ 0) (a : ℝ) :
    X * rotor (2 * a) = X ↔ cos a = 1 := by
  constructor
  · intro h
    have hr := congrArg (fun z => z * reverse (rotor (2 * a))) h
    simp only [mul_assoc, rotor_mul_reverse, mul_one] at hr
    have e : (2 * cos a) • X = (2 : ℝ) • X := by
      calc
        _ = X * (rotor (2 * a) + reverse (rotor (2 * a))) := by
          rw [reverse_rotor]
          simp only [rotor, show (2 * a) / 2 = a by ring, mul_add, mul_smul_comm, mul_one, mul_sub]
          module
        _ = _ := by rw [mul_add, h, ← hr]; module
    have e' : (2 * cos a - 2) • X = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr e
    linarith [(smul_eq_zero.mp e').resolve_right hx]
  · intro hc
    have hs : sin a = 0 := by nlinarith [sin_sq_add_cos_sq a]
    simp [rotor, show (2 * a) / 2 = a by ring, hc, hs]

theorem circleMode_nonzero {ψ : Spacetime → STA} {x : Spacetime}
    (hx : ψ x ≠ 0) (θ k y : ℝ) : circleMode θ k ψ y x ≠ 0 := by
  intro h
  have e := congrArg (fun z => expI (-(θ / 2)) * z * reverse (rotor (2 * k * y))) h
  simp only [circleMode, mul_assoc, rotor_mul_reverse, mul_one, mul_zero, zero_mul] at e
  exact hx (by simpa only [← mul_assoc, expI_mul, neg_add_cancel, expI_zero, one_mul] using e)

/-- Single-valued boundary (φ=0), or prescribed right phase (φ arbitrary).
The radius and twist are inputs. The equation forces an affine integer
lattice of momenta. A nonzero field is essential. -/
theorem circle_twist {ψ : Spacetime → STA} (hne : ∃ x, ψ x ≠ 0)
    (θ k φ : ℝ) {R : ℝ} (hr : 0 < R) :
    (∀ y x, circleMode θ k ψ (y + 2 * π * R) x =
      circleMode θ k ψ y x * rotor (2 * (2 * π * φ))) ↔
      ∃ n : ℤ, k = (φ + n) / R := by
  have hiff (y : ℝ) (x : Spacetime) :
      circleMode θ k ψ (y + 2 * π * R) x = circleMode θ k ψ y x * rotor (2 * (2 * π * φ)) ↔
      circleMode θ k ψ y x * rotor (2 * (2 * π * (k * R - φ))) = circleMode θ k ψ y x := by
    let U := circleMode θ k ψ y x
    have h : circleMode θ k ψ (y + 2 * π * R) x =
        U * rotor (2 * (2 * π * (k * R - φ))) * rotor (2 * (2 * π * φ)) := by
      unfold U circleMode
      simp only [mul_assoc, rotor_add]
      congr 3
      ring
    rw [h]
    constructor
    · intro he
      have e := congrArg (fun z => z * reverse (rotor (2 * (2 * π * φ)))) he
      simpa only [mul_assoc, rotor_mul_reverse, mul_one, U] using e
    · intro he
      exact congrArg (· * rotor (2 * (2 * π * φ))) he
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hne
    have he := (rotor_fixes (circleMode_nonzero hx θ k 0) _).mp
      ((hiff 0 x).mp (h 0 x))
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp he
    refine ⟨n, ?_⟩
    rw [eq_div_iff hr.ne']
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)
    linarith
  · rintro ⟨n, hn⟩ y x
    apply (hiff y x).mpr
    by_cases hx : ψ x = 0
    · simp [circleMode, hx]
    apply (rotor_fixes (circleMode_nonzero hx _ _ _) _).mpr
    rw [(eq_div_iff hr.ne').mp hn, add_sub_cancel_left, mul_comm]
    exact cos_int_mul_two_pi n

end Zitter.MassScale
