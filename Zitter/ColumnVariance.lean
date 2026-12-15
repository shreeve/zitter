/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DiracDisplacement

/-!
# A variance bound with a vanishing real cross term

If V is orthogonal to βU in the real pairing on the slab, project U
off βU before using Cauchy–Schwarz. The gain is one minus the squared
mean scalar density. All three columns can vanish on sets of positive
measure and no inverse density is needed.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev β₀ := CorrelationCircle.B

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → Col}

theorem integral_columnPair (hu : Integrable (fun x => waveCurrent (u x) 0) μ)
    (hv : Integrable (fun x => waveCurrent (v x) 0) μ)
    (hi : Integrable (fun x => columnPair (u x) (v x)) μ) :
    (∫ x, columnPair (u x) (v x) ∂μ)^2 ≤
      (∫ x, waveCurrent (u x) 0 ∂μ) * (∫ x, waveCurrent (v x) 0 ∂μ) := by
  have nonneg (r : ℝ) : 0 ≤ (∫ x, waveCurrent (v x) 0 ∂μ) * (r * r) +
      (2 * ∫ x, columnPair (u x) (v x) ∂μ) * r + (∫ x, waveCurrent (u x) 0 ∂μ) := by
    have e : 0 ≤ ∫ x, waveCurrent (u x + r • v x) 0 ∂μ :=
      integral_nonneg fun _ => density_nonneg _
    simp_rw [density_shift] at e
    have j : Integrable (fun x => waveCurrent (u x) 0 + 2*r*columnPair (u x) (v x)) μ :=
      hu.add (hi.const_mul _)
    rw [integral_add j (hv.const_mul _), integral_add hu (hi.const_mul _),
      integral_const_mul, integral_const_mul] at e
    linarith only [e]
  have w := discrim_le_zero nonneg
  unfold discrim at w
  linarith only [w]

private theorem projection (u : Col) (s : ℝ) :
    waveCurrent (u + (-s) • β₀.mulVec u) 0 =
    (1 + s^2) * waveCurrent u 0 - 2*s * scalarDensity u := by
  rw [density_shift, beta_density, columnPair, scalarDensity]
  unfold β₀
  ring

/-- Project out βu before taking the real pairing. The squared norm of
u is P and its scalar integral is P s. -/
theorem column_variance {P s : ℝ}
    (hu : Integrable (fun x => waveCurrent (u x) 0) μ)
    (hv : Integrable (fun x => waveCurrent (v x) 0) μ)
    (hs : Integrable (fun x => scalarDensity (u x)) μ)
    (hi : Integrable (fun x => columnPair (u x) (v x)) μ)
    (hj : Integrable (fun x => columnPair (β₀.mulVec (u x)) (v x)) μ)
    (n : (∫ x, waveCurrent (u x) 0 ∂μ) = P)
    (sc : (∫ x, scalarDensity (u x) ∂μ) = P * s)
    (zero : (∫ x, columnPair (β₀.mulVec (u x)) (v x) ∂μ) = 0) :
    (∫ x, columnPair (u x) (v x) ∂μ)^2 ≤
      P * (1 - s^2) * ∫ x, waveCurrent (v x) 0 ∂μ := by
  let w (x) := u x + (-s) • β₀.mulVec (u x)
  have hw : Integrable (fun x => waveCurrent (w x) 0) μ := by
    simp only [w, projection]
    exact (hu.const_mul _).sub (hs.const_mul _)
  have h : Integrable (fun x => columnPair (w x) (v x)) μ := by
    simp only [w, columnPair_add, columnPair_smul]
    exact hi.add (hj.const_mul _)
  have a : (∫ x, waveCurrent (w x) 0 ∂μ) = P * (1 - s^2) := by
    simp only [w, projection]
    rw [integral_sub (hu.const_mul _) (hs.const_mul _), integral_const_mul,
      integral_const_mul, n, sc]
    ring
  have e := integral_columnPair hw hv h
  rw [a] at e
  simp only [w, columnPair_add, columnPair_smul] at e
  rw [integral_add hi (hj.const_mul _), integral_const_mul, zero, mul_zero, add_zero] at e
  exact e

/-- Squared distance to a multiple of the spinor projected off βu.
This quadratic retains the remainder discarded in the variance bound. -/
theorem column_residual {P s : ℝ}
    (hu : Integrable (fun x => waveCurrent (u x) 0) μ)
    (hv : Integrable (fun x => waveCurrent (v x) 0) μ)
    (hs : Integrable (fun x => scalarDensity (u x)) μ)
    (hi : Integrable (fun x => columnPair (u x) (v x)) μ)
    (hj : Integrable (fun x => columnPair (β₀.mulVec (u x)) (v x)) μ)
    (n : (∫ x, waveCurrent (u x) 0 ∂μ) = P)
    (sc : (∫ x, scalarDensity (u x) ∂μ) = P * s)
    (zero : (∫ x, columnPair (β₀.mulVec (u x)) (v x) ∂μ) = 0)
    (r : ℝ) :
    let f := fun x => waveCurrent (v x + (-r) • (u x + (-s) • β₀.mulVec (u x))) 0
    Integrable f μ ∧ (∫ x, f x ∂μ) =
      (∫ x, waveCurrent (v x) 0 ∂μ) - 2*r*(∫ x, columnPair (u x) (v x) ∂μ) +
      r^2 * (P * (1 - s^2)) := by
  let w (x) := u x + (-s) • β₀.mulVec (u x)
  have hw : Integrable (fun x => waveCurrent (w x) 0) μ := by
    simp only [w, projection]
    exact (hu.const_mul _).sub (hs.const_mul _)
  have h : Integrable (fun x => columnPair (w x) (v x)) μ := by
    simp only [w, columnPair_add, columnPair_smul]
    exact hi.add (hj.const_mul _)
  have a : (∫ x, waveCurrent (w x) 0 ∂μ) = P * (1 - s^2) := by
    simp only [w, projection]
    rw [integral_sub (hu.const_mul _) (hs.const_mul _), integral_const_mul,
      integral_const_mul, n, sc]
    ring
  have k : (∫ x, columnPair (w x) (v x) ∂μ) = ∫ x, columnPair (u x) (v x) ∂μ := by
    simp only [w, columnPair_add, columnPair_smul]
    rw [integral_add hi (hj.const_mul _), integral_const_mul, zero, mul_zero, add_zero]
  have e (x) : waveCurrent (v x + (-r) • (w x)) 0 =
      waveCurrent (v x) 0 + 2*(-r)*columnPair (w x) (v x) + (-r)^2 * waveCurrent (w x) 0 := by
    rw [density_shift, columnPair_swap]
  change Integrable (fun x => waveCurrent (v x + (-r) • w x) 0) μ ∧
    (∫ x, waveCurrent (v x + (-r) • w x) 0 ∂μ) = _
  simp_rw [e]
  have v₁ : Integrable (fun x => waveCurrent (v x) 0 + 2*(-r)*columnPair (w x) (v x)) μ :=
    hv.add (h.const_mul _)
  exact ⟨v₁.add (hw.const_mul _), by
    rw [integral_add v₁ (hw.const_mul _), integral_add hv (h.const_mul _),
      integral_const_mul, integral_const_mul, k, a]
    ring⟩

end Zitter.SelfField
