/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingSpectrum

/-!
# Round density forces diagonal mixing on a rotating null set

With one power of the Hopf coordinates the polynomial identity
leaves a constant and a monomial. A unitary mixing matrix can
realize the pair only at chart radius one. This is also the
case with a vanishing axial dipole.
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

open Polynomial
variable {p p' : Polynomial ℂ}

variable {ω s b : ℝ} {n : ℕ}

variable {γ : ℝ → Spacetime}

theorem diagonal_unitary_iff (u v : ℂ) :
    !![u,0;0,v] ∈ Matrix.unitaryGroup (Fin 2) ℂ ↔ ‖u‖ = 1 ∧ ‖v‖ = 1 := by
  have e (a : ℂ) : star a*a = 1 ↔ ‖a‖ = 1 := by
    rw [← complex_sq_eq, Complex.ofReal_eq_one, sq_eq_one_iff,
      or_iff_left (by linarith [norm_nonneg a] : ‖a‖ ≠ -1)]
  rw [unitary_columns]
  simp only [star_zero, zero_mul, mul_zero, add_zero, zero_add, e, and_true]

theorem diagonal_dipole (h : chargeAt (hopfMix m u 0 0 v) t ≠ 0) :
    ∫ y, dipoleDensity (hopfMix m u 0 0 v) t y = 0 := by
  have hi := Integrable.of_integral_ne_zero ((profile_charge _ _).trans_ne h)
  rw [(hopf_dipole_overlap one_ne_zero (by norm_num : (5:ℝ) ≠ 0)
      (hopfMix_dirac one_ne_zero m u 0 0 v) (hopfMix_smooth m u 0 0 v)
      (fun _ => hopfMix_zero one_ne_zero m u 0 0 v _) hi).2, hopfMix_integrated]
  simp

theorem hopfPair_diagonal (p p' : Polynomial ℂ) (h : p.natDegree = 0)
    (w : p' = C v * (X * p)) (m : ℝ) :
    hopfPair 1 p p' m = hopfMix m (π*p.coeff 0) 0 0 (v*(π*p.coeff 0)) := by
  rw [hopfPair_linear,w]
  have a : p.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [a, coeff_C_mul, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul]
  simp only [mul_zero]
  congr 1
  ring

theorem ring_linear (hm : 0 < m) (hp : p.natDegree ≤ 1) (hr : p'.natDegree ≤ 1)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (hω : 0 < ω) (spots : ∃ᶠ r in 𝓝[≠] s, NullAt (hopfPair 1 p p' m) (γ r)) :
    z ≠ 0 ∧ 2*m = ω ∧ ∃ (u ε : ℂ), u ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      hopfPair 1 p p' m = hopfMix m u 0 0 (ε / z * u) := by
  obtain ⟨nz,n,ε,a,b,d,e,k,w⟩ := ring_necessary hm hp hr path hω spots
  have h : n = 1 := by omega
  rw [h,Nat.cast_one,one_mul] at d
  rw [h,pow_one,pow_one] at w
  obtain ⟨⟨r,hp0⟩,_⟩ := ring_continuation hp hr path spots
  have a : p.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero a,eval_C] at hp0
  exact ⟨nz,d,_,ε,mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne') hp0,e,
    hopfPair_diagonal p p' a w m⟩

end Zitter.SelfField
