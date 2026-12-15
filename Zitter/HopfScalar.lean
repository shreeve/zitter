/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfFibres

/-!
# Removing the spin frame

Multiplication by √R after the spin frame recovers exactly the
two scalar amplitudes of a zero mode. The spatial equation fixes
their weights under a common phase of the sphere coordinates.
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

/-- Scalar in the moving frame, with the radial factor removed.
For a positive-amplitude zero mode the surviving indices are 0 and 2. -/
def hopfScalar (ψ : Spinor) (j : Fin 4) (x : Spacetime) : ℂ :=
  (√(lossDen x) : ℂ) * spinComponents ψ x j

theorem hopfScalar_smooth (hψ : ContDiff ℝ 2 ψ) (j : Fin 4) :
    ContDiff ℝ 2 (hopfScalar ψ j) :=
  (Complex.ofRealCLM.contDiff.comp (lossDen_smooth.sqrt (fun x => (lossDen_pos x).ne'))).mul
    (contDiff_pi.mp (frame_spatial_smooth hψ) j)

theorem hopfScalar_zero (j : Fin 4) (x : Spacetime) : hopfScalar 0 j x = 0 := by
  simp [hopfScalar, spinComponents]

theorem hopfScalar_loss (u v : ℂ) (x : Spacetime) :
    hopfScalar (lossWave 0 u v) 0 x = u ∧ hopfScalar (lossWave 0 u v) 2 x = v := by
  have d : (lossDen x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lossDen_pos x).ne'
  have r : (↑(√(lossDen x)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (lossDen_pos x)).ne'
  simp [hopfScalar, spinComponents, lossWave, Matrix.mulVec_smul, frame_lossSeed,
    Complex.real_smul, lossFactor]
  constructor <;> field_simp

theorem aligned_loss (e : spinComponents ψ x 1 = 0 ∧ spinComponents ψ x 3 = 0) :
    ψ x = lossWave 0 (hopfScalar ψ 0 x) (hopfScalar ψ 2 x) x := by
  have k (z w : ℂ) :
      spinComponents (lossWave 0 z w) x 1 = 0 ∧ spinComponents (lossWave 0 z w) x 3 = 0 := by
    simp [spinComponents, lossWave, Matrix.mulVec_smul, frame_lossSeed]
  let a := hopfScalar ψ 0 x
  let b := hopfScalar ψ 2 x
  have aux : spinComponents ψ x = spinComponents (lossWave 0 a b) x := by
    have h (j : Fin 4) (h : hopfScalar ψ j x = hopfScalar (lossWave 0 a b) j x) :
        spinComponents ψ x j = spinComponents (lossWave 0 a b) x j :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (lossDen_pos x)).ne') h
    funext j
    fin_cases j
    · exact h 0 (hopfScalar_loss a b x).1.symm
    · exact e.1.trans (k a b).1.symm
    · exact h 2 (hopfScalar_loss a b x).2.symm
    exact e.2.trans (k a b).2.symm
  have p := congrArg (spinFrame (-x)).mulVec aux
  simp only [spinComponents, Matrix.mulVec_mulVec, spinFrame_neg, Matrix.smul_mulVec,
    Matrix.one_mulVec] at p
  exact smul_right_injective Col (lossDen_pos x).ne' p

theorem hopfScalar_density (e : spinComponents ψ x 1 = 0 ∧ spinComponents ψ x 3 = 0) :
    ‖hopfScalar ψ 0 x‖ ^ 2 + ‖hopfScalar ψ 2 x‖ ^ 2 =
      lossDen x ^ 2 * waveCurrent (ψ x) 0 := by
  rw [aligned_loss e, loss_density]
  have p := lossDen_pos x
  field_simp

theorem integrate_phase {f : ℝ → ℂ} {c : ℂ}
    (d : ∀ s, HasDerivAt f (c * f s) s) (s : ℝ) :
    f s = Complex.exp (c * s) * f 0 := by
  let h (r : ℝ) := Complex.exp (-c * r) * f r
  have k (r : ℝ) : HasDerivAt h 0 r := by
    have e := (((hasDerivAt_id' r).ofReal_comp.const_mul (-c)).cexp).mul (d r)
    rw [show Complex.exp (-c * (r:ℂ)) * (-c * (↑(1:ℝ))) * f r +
        Complex.exp (-c * r) * (c * f r) = 0 by push_cast; ring] at e
    exact e
  have e : h s = h 0 := is_const_of_deriv_eq_zero
    (fun r => (k r).differentiableAt) (fun r => (k r).deriv) _ _
  simp only [h, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at e
  rw [← e, ← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]

theorem hopfScalar_orbit
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (hj : j = 0 ∨ j = 2) (ht : x 0 = t) (hx : hopfU x ≠ 0) (s : ℝ) :
    hopfScalar ψ j (hopfOrbit x s) =
      Complex.exp (↑(g-3) * Complex.I * s) * hopfScalar ψ j x := by
  have p := integrate_phase (f := fun r => hopfScalar ψ j (hopfOrbit x r))
    (c := ↑(g-3) * Complex.I) (fun r => by
      simpa only [hopfScalar] using hopf_transport_line hq hg hψ zero hi hj ht hx r) s
  rwa [hopfOrbit_initial] at p

theorem hopfScalar_weight
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (weight : g = 3 + 2 * k) (hj : j = 0 ∨ j = 2) (ht : x 0 = t)
    (hx : hopfU x ≠ 0) (s : ℝ) :
    hopfScalar ψ j (hopfOrbit x s) = hopfTurn s ^ k * hopfScalar ψ j x := by
  rw [hopfScalar_orbit hq hg hψ zero hi hj ht hx, hopfTurn, ← Complex.exp_natCast_mul, weight]
  congr 2
  push_cast
  ring

end Zitter.SelfField
