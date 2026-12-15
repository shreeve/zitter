/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.WeightedSpin

/-!
# The cancellation on a weakly coupled branch

Units m = 1. Put ε² = 1 − ω². A real spin-up lower component f gives
the upper component ε σ·p f / 2 at leading order in the project's matrix
convention. The expansion of the actual profiles is an analytic input.
The finite error estimates below need no asymptotic notation.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Leading column on the scale y = ε x. d is the real gradient of f. -/
def pauliLift (ε f : ℝ) (d : Space) : Fin 4 → ℂ :=
  ![⟨0, -ε*d 2/2⟩, ⟨ε*d 1/2, -ε*d 0/2⟩, f, 0]

/-- The leading number flow is half the transverse rotation of the
gradient of f². The norms of the upper and down-spin blocks differ. -/
theorem pauli_current (ε f : ℝ) (d : Space) :
    let u := pauliLift ε f d
    current3 u = WithLp.toLp 2 ![-ε*f*d 1, ε*f*d 0, 0] ∧
    upperWeight u = ε^2 * ‖d‖^2 / 4 ∧
    downWeight u = ε^2 * (d 0^2 + d 1^2) / 4 := by
  intro u
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [u, pauliLift, current3, waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring
  · simp [u, pauliLift, upperWeight, Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring
  · simp [u, pauliLift, downWeight, Complex.sq_norm, Complex.normSq_apply]
    ring

/-- Test the limiting normalized Choquard equation on f, and vary its
scale while preserving the norm. T = ∫|∇f|², C is the Coulomb double
integral of f², and b is the limiting coupling divided by ε. -/
theorem choquard_coefficients {T b C : ℝ} (eigen : T / 2 - b * C = -1 / 2)
    (critical : HasDerivAt (fun r : ℝ => r ^ 2 * T / 2 - r * b * C / 2) 0 1) :
    T = 1/3 ∧ b*C = 2/3 := by
  have h := hasDerivAt_id' (1:ℝ)
  have e := critical.unique (((h.pow 2).mul_const T |>.div_const 2).sub
    (((h.mul_const b).mul_const C).div_const 2))
  norm_num at e
  constructor <;> linarith

/-- Equal directional averages give down-spin weight ε²/18, the
interaction correction −4ε²/9 and a total-energy reduction ε²/6.
The coefficient 1/2 is the leading frequency shift. -/
theorem radial_coefficients {T Z b C Cz : ℝ}
    (hT : T = 1 / 3) (hC : b * C = 2 / 3) (hz : Z = T / 3) (hc : Cz = C / 3) :
    (T-Z)/4 = 1/18 ∧ b*(C+Cz)/2 = 4/9 ∧ T/2 = 1/6 ∧
    1/2 - (T-Z)/4 - b*(C+Cz)/2 = 0 := by
  rw [hz, hc, hT]
  constructor
  · norm_num
  exact ⟨by linarith, by norm_num, by linarith⟩

/-- The explicit remainder at finite ε. w = −ω, B = −M in bare units,
R is the total-energy mass ratio, N the spin-down probability and d the
full correction gD. The four error bounds are inputs. In particular an
O(ε⁴) remainder in the profile observables suffices for fourth-order
cancellation in the bare moment. -/
theorem branch_cancellation {w ε J N d B R r : ℝ}
    (gap : w ^ 2 + ε ^ 2 = 1) (hw : 1 / 2 ≤ w)
    (moment : w * B = J + 1 / 2 - N + d)
    (angular : |J - 1 / 2| ≤ r) (down : |N - ε ^ 2 / 18| ≤ r)
    (mag : |d + 4 * ε ^ 2 / 9| ≤ r) (energy : |R - (1 - ε ^ 2 / 6)| ≤ r)
    (hR : 0 ≤ R) (h₁ : R ≤ 1) :
    |B - 1| ≤ ε^4 + 6*r ∧ |R*B - (1 - ε^2/6)| ≤ ε^4 + 7*r := by
  have er : 0 ≤ r := (abs_nonneg _).trans angular
  have h : 0 ≤ 1-w := by nlinarith [sq_nonneg ε]
  have e : 1-w ≤ ε^2 := by nlinarith
  have c : 0 ≤ 1-w-ε^2/2 := by nlinarith [sq_nonneg (1-w)]
  have k : 1-w-ε^2/2 ≤ ε^4/2 := by linarith [pow_le_pow_left₀ h e 2]
  obtain ⟨ja, jb⟩ := abs_le.mp angular
  obtain ⟨na, nb⟩ := abs_le.mp down
  obtain ⟨da, db⟩ := abs_le.mp mag
  have m : |w*(B-1)| ≤ ε^4/2 + 3*r := by
    rw [abs_le]
    constructor <;> linarith [pow_nonneg (sq_nonneg ε) 2]
  rw [abs_mul, abs_of_pos (by linarith : 0 < w)] at m
  have b : |B-1| ≤ ε^4 + 6*r := by
    linarith [mul_le_mul_of_nonneg_right hw (abs_nonneg (B-1))]
  refine ⟨b, ?_⟩
  rw [show R*B - (1 - ε^2/6) = R*(B-1) + (R-(1-ε^2/6)) by ring]
  have t := abs_add_le (R*(B-1)) (R-(1-ε^2/6))
  rw [abs_mul, abs_of_nonneg hR] at t
  linarith [mul_le_of_le_one_left (abs_nonneg (B-1)) h₁]

/-- Omitting the combined electric and magnetic correction in the leading comparison breaks the
cancellation. This is an algebraic control, not a new solution. -/
theorem no_field_control {w ε B : ℝ} (gap : w ^ 2 + ε ^ 2 = 1) (h : w ≤ 1)
    (hw : 0 < w) (eq : w * B = 1 - ε ^ 2 / 18) :
    1 + 4*ε^2/9 ≤ B := by
  apply (mul_le_mul_iff_right₀ hw).mp
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg ε), sq_nonneg (1-w)]

end Zitter.SelfField
