/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PauliIntegral
import Zitter.DensityUncertainty
import Zitter.RulerTransport

/-!
# An uncertainty bound with magnetic screening

A magnetic field can reduce the squared spatial Dirac action at
fixed momentum. Its contribution is limited by its own field energy.
First prove the estimate on compact slices, with no field equations.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

open Real
variable {t k : ℝ}

private theorem magnetic_root {X b H : ℝ} (hx : 0 ≤ X) (hb : 0 ≤ b) (hh : 0 ≤ H)
    (h : X ^ 4 ≤ H + b * X ^ 3) :
    X^2 ≤ √(32/27) * √H + b^2 := by
  rcases le_total X b with le | le
  · exact (pow_le_pow_left₀ hx le _).trans (le_add_of_nonneg_left (by positivity))
  rw [← sub_le_iff_le_add, ← sq_le_sq₀ (sub_nonneg.mpr (pow_le_pow_left₀ hb le _))
    (by positivity), mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hh]
  have p := mul_nonneg (mul_nonneg (sub_nonneg.mpr le) (sq_nonneg (X-3*b)))
    (show 0 ≤ 5*X+3*b by positivity)
  linarith only [p, h]

private theorem screen {D A F c S q : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ A) (hf : 0 ≤ F)
    (size : S ^ 2 ≤ 64 / 27 * D ^ 3) (spin : c ^ 2 ≤ 2 * q ^ 2 * F * S)
    (pauli : A = D + c) :
    √D ≤ √(32/27) * √A + √(256/27)*q^2*F := by
  let X := √(√D)
  let b := √(√(256/27)*q^2*F)
  have x : 0 ≤ X := sqrt_nonneg _
  have y : 0 ≤ b := sqrt_nonneg _
  have e : X^2 = √D := Real.sq_sqrt (sqrt_nonneg _)
  have d : X^4 = D := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, e, Real.sq_sqrt hd]
  have f : b^2 = √(256/27)*q^2*F := Real.sq_sqrt (by positivity)
  have v : S ≤ (√(256/27) / 2) * X ^ 6 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    rw [← d] at size
    linarith only [size]
  have w : -c ≤ b * X ^ 3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq, mul_pow, f]
    apply spin.trans
    linarith only [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 2*q^2*F)]
  rw [← e, ← f]
  exact magnetic_root x y ha (by linarith only [pauli, d, w])

theorem density_on_slice (hψ : ContDiff ℝ 1 ψ)
    (cp : HasCompactSupport (fun x => ψ (slice t x))) :
    let ρ := fun x => waveCurrent (ψ (slice t x)) 0
    ContDiff ℝ 1 ρ ∧ HasCompactSupport ρ := by
  exact ⟨(smooth_current 0).comp (hψ.comp (smooth_slice t)),
    cp.comp_left (g := fun u => waveCurrent u 0) (by simp [waveCurrent])⟩

/-- A compact slice with charge at most one. The momentum norm is
bounded by the spatial Dirac action norm plus a fixed multiple of
the electromagnetic energy, including arbitrary magnetic fields. -/
theorem magnetic_momentum (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (cp : HasCompactSupport (fun x => ψ (slice t x)))
    (mass : chargeAt ψ t ≤ 1) (he : Integrable (fun x => fieldDensity a (t, x))) (q : ℝ) :
    √(∫ x, momentumSquare q a ψ (slice t x)) ≤
      √(32/27) * √(∫ x, actionDensity q a ψ (t, x)) +
      √(256/27)*q^2 * ∫ x, fieldDensity a (t, x) := by
  let ρ (x) := waveCurrent (ψ (slice t x)) 0
  let d (x) := momentumSquare q a ψ (slice t x)
  have hc : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  obtain ⟨hr, cs⟩ := density_on_slice hc cp
  have i : Integrable d := momentumSquare_integrable ha hψ cp q
  have m₁ : (∫ x, ρ x) ≤ 1 := (profile_charge ψ t).trans_le mass
  have size := density_sobolev_sum hr cs i (fun _ => density_nonneg _)
    (fun _ => momentumSquare_nonneg _ _ _ _) m₁ (density_gradient hc q a t)
  have ir : Integrable (fun x => ρ x ^ 2) := (hr.continuous.pow 2).integrable_of_hasCompactSupport
    (by simp only [sq]; exact cs.mul_left)
  obtain ⟨ic, e⟩ := pauli_integral ha hψ cp q
  have j := integral_sq_of_pointwise (he.const_mul (2*q^2)) ir ic
    (fun x => mul_nonneg (by positivity) (radiation_nonneg _ _)) (fun _ => sq_nonneg _)
    (fun x => pauliCorrection_bound q a ψ (slice t x))
  rw [integral_const_mul] at j
  exact screen (integral_nonneg fun _ => momentumSquare_nonneg _ _ _ _)
    (integral_nonneg fun _ => density_nonneg _) (integral_nonneg fun _ => radiation_nonneg _ _)
    size j e

/-- A detector of inverse length k, on a compact slice. -/
theorem compact_uncertainty (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (cp : HasCompactSupport (fun x => ψ (slice t x)))
    (mass : chargeAt ψ t ≤ 1) (he : Integrable (fun x => fieldDensity a (t, x)))
    (hk : 0 < k) (q : ℝ) :
    let U := rulerReading ψ t k
    k * (U + 2*U^2) ≤ √(32/27) * √(∫ x, actionDensity q a ψ (t, x)) +
      √(256/27)*q^2 * ∫ x, fieldDensity a (t, x) := by
  have h : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  obtain ⟨hr, cs⟩ := density_on_slice h cp
  exact (density_uncertainty hr cs (momentumSquare_integrable ha hψ cp q)
    (fun _ => density_nonneg _) (fun _ => momentumSquare_nonneg _ _ _ _)
    ((profile_charge ψ t).trans_le mass) (density_gradient h q a t) hk).trans
    (magnetic_momentum ha hψ cp mass he q)

end Zitter.SelfField
