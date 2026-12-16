/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfWeight

/-!
# Normalized clocks at every positive allowed amplitude

The angular pattern is arbitrary within the product family.
It changes the density and the nodal set. The same relative
phase and the same local signed speed apply to all of them.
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
variable {L : List (ℂ × ℂ)}

private abbrev amp (L : List (ℂ × ℂ)) := (√(2 * hopfWeight L))⁻¹

/-- Equal sectors, normalized for every list without the zero pair. -/
def hopfClock (L : List (ℂ × ℂ)) (m : ℝ) : Spinor := hopfMode L m (amp L) (amp L)

theorem hopfClock_smooth (L : List (ℂ × ℂ)) (m : ℝ) :
    ContDiff ℝ 2 (hopfClock L m) := hopfMode_smooth _ _ _ _

theorem hopfClock_dirac (hq : q ≠ 0) (L : List (ℂ × ℂ)) (m : ℝ) :
    DiracMatrixA m 1 q (hopfPotential q (3 + 2 * L.length)) (hopfClock L m) :=
  hopfMode_dirac hq _ _ _ _

theorem hopfClock_zero (hq : q ≠ 0) (L : List (ℂ × ℂ)) (m : ℝ) (x : Spacetime) :
    spatialAction q (hopfPotential q (3 + 2 * L.length)) (hopfClock L m) x = 0 :=
  hopfMode_zero hq _ _ _ _ _

theorem hopfClock_rate (q g : ℝ) (L : List (ℂ × ℂ)) (m : ℝ) (x : Spacetime) :
    kineticColumn q (hopfPotential q g) (hopfClock L m) 0 x =
      m • CorrelationCircle.B.mulVec (hopfClock L m x) := hopfMode_rate _ _ _ _ _ _ _

theorem hopfClock_initial (L : List (ℂ × ℂ)) (m n : ℝ) (y : Space) :
    hopfClock L m (slice 0 y) = hopfClock L n (slice 0 y) := by
  simp [hopfClock, hopfMode, lossWave, slice]

theorem hopfClock_charge (hL : (0, 0) ∉ L) (m t : ℝ) :
    chargeAt (hopfClock L m) t = 1 := by
  have h := hopfWeight_pos_iff.mpr hL
  rw [hopfClock, hopfMode_charge, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← two_mul]
  unfold amp
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem hopfClock_nil (m : ℝ) : hopfClock [] m = lossClock m := by
  unfold hopfClock amp
  rw [hopfMode_nil, hopfWeight_examples.1, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq Real.pi_pos.le]
  rfl

theorem hopfClock_charge_iff (m t : ℝ) :
    chargeAt (hopfClock L m) t = 1 ↔ (0, 0) ∉ L := by
  refine ⟨fun e h => ?_, fun h => hopfClock_charge h _ _⟩
  have k : hopfClock L m = 0 := by
    funext y
    simp [hopfClock, hopfMode, hopfProduct_zero h]
  simp [k, chargeAt, density_sum_sq] at e

theorem hopfClock_examples (m t : ℝ) :
    chargeAt (hopfClock [(1,0)] m) t = 1 ∧ chargeAt (hopfClock [(0,0)] m) t ≠ 1 ∧
      hopfClock [(1,0)] m (slice t 0) = 0 := by
  refine ⟨hopfClock_charge (by simp) _ _, by simp [hopfClock_charge_iff], ?_⟩
  have h : hopfU (slice t 0) = 0 := by apply Complex.ext <;> simp [hopfU, slice]
  simp only [hopfClock, hopfMode_cons, hopfLinear_U, h, zero_smul]

theorem current_complex_scale (w : ℂ) (u : Col) (i : Fin 4) :
    waveCurrent (w • u) i = ‖w‖ ^ 2 * waveCurrent u i := by
  have h (v : Col) :
      (star (w • u) ⬝ᵥ w • v).re = ‖w‖ ^ 2 * (star u ⬝ᵥ v).re := by
    rw [StarModule.star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  fin_cases i
  · exact h u
  · change (star (w • u) ⬝ᵥ (A 0).mulVec (w • u)).re = _
    rw [Matrix.mulVec_smul]
    exact h _
  · change (star (w • u) ⬝ᵥ (A 1).mulVec (w • u)).re = _
    rw [Matrix.mulVec_smul]
    exact h _
  · change (star (w • u) ⬝ᵥ (A 2).mulVec (w • u)).re = _
    rw [Matrix.mulVec_smul]
    exact h _

theorem hopfClock_flow (L : List (ℂ × ℂ)) (m : ℝ) (x : Spacetime) (i : Fin 3) :
    waveCurrent (hopfClock L m x) i.succ =
      -cos (2*m*x 0) * waveCurrent (hopfClock L m x) 0 *
        lossAxis x i.succ / lossDen x := by
  rw [hopfClock, hopfMode, current_complex_scale, current_complex_scale,
    loss_current, loss_density, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  simp only [div_eq_mul_inv]
  ring

theorem hopfClock_static (L : List (ℂ × ℂ)) (m : ℝ) (x : Spacetime) :
    firstD (fun z => waveCurrent (hopfClock L m z) 0) 0 x = 0 := by
  apply rate_density (q := 1) (a := hopfPotential 1 0) (c := 0) (d := m)
    ((hopfClock_smooth L m).of_le (by decide))
  rw [hopfClock_rate, zero_smul, zero_add]

theorem hopfClock_dipole (hL : (0, 0) ∉ L) (m t : ℝ) :
    Integrable (dipoleDensity (hopfClock L m) t) ∧
    (∫ y, dipoleDensity (hopfClock L m) t y) = -cos (2*m*t) := by
  have d := (hopfClock_smooth L m).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have v := hopf_dipole (b := -cos (2*m*t)) (hopfClock_dirac one_ne_zero L m) d
    (hopfMode_integrable L m _ _ t) (fun _ => hopfClock_static L m _)
    (fun y i => hopfClock_flow L m (slice t y) i)
  rwa [hopfClock_charge hL, mul_one] at v

end Zitter.SelfField
