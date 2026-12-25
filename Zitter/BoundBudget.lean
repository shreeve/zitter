/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSharp

/-!
# The hyperfine shortfall bounds the weighted spinor error
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {a b u m E : ℝ} {V P Q : ℝ → ℝ} {n : ℕ}

/-- The orthogonal component in the Coulomb frame before dividing
both components by sqrt(1+k^2). -/
def across (a : ℝ) (P Q : ℝ → ℝ) (r : ℝ) := Q r - ratio a * P r

/-- A pointwise nonnegative quantity whose integral is controlled by
the two magnetic observations. -/
def leakage (m a : ℝ) (P Q : ℝ → ℝ) (r : ℝ) :=
  (1 + root a / (m * a) * r⁻¹) * across a P Q r ^ 2

theorem Radial.integrated_defect (h : Radial m E V P Q) (ha : 0 < a) (hu : a < 1)
    (i : IntegrableOn (fun r => invPower n r * density P Q r) (Ioi 0)) :
    let T := fun r => invPower n r * (1 + root a) * across a P Q r ^ 2
    IntegrableOn T (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), T r) =
      invMoment n (density P Q) - root a * invMoment n (balance P Q) -
      a * invMoment n (flow P Q) := by
  have eq : (fun r => invPower n r * (1 + root a) * across a P Q r ^ 2) =
      fun r => invPower n r * density P Q r - root a * (invPower n r * balance P Q r) -
        a * (invPower n r * flow P Q r) := by
    funext r
    rw [across, mul_assoc, ← current_square_defect P Q r ha hu]
    ring
  dsimp only
  rw [eq]
  have j := (h.inverse_balance i).integrable.const_mul (root a)
  have k := (h.inverse_flow i).integrable.const_mul a
  have ij : IntegrableOn (fun s => invPower n s * density P Q s -
      root a * (invPower n s * balance P Q s)) (Ioi 0) := i.integrable.sub j
  refine ⟨ij.integrable.sub k, ?_⟩
  unfold invMoment
  rw [integral_sub ij k, integral_sub i j, integral_const_mul, integral_const_mul]

theorem deficit_ladder {D₀ D₁ D₂ J₀ J₁ J₂ L₀ L₁ L₂ : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hu : 1 / 2 < u) (e : a ^ 2 + u ^ 2 = 1)
    (v₀ : L₀ = u * D₀) (v₁ : L₁ = m * J₀) (v₂ : 2 * L₂ - D₂ = 2 * m * J₁)
    (p₁ : u * D₁ ≤ L₁) (p₂ : u * D₂ ≤ L₂) (q₂ : J₂ ≤ a * D₂) :
    D₀ - u * L₀ - a * J₀ + u / (m * a) * (D₁ - u * L₁ - a * J₁) ≤
      a ^ 2 * D₀ - u * (2 * u - 1) / (2 * m ^ 2 * a) * J₂ := by
  have up : 0 < u := by linarith
  have hp : 0 < 2 * u - 1 := by linarith
  have w : D₁ - u * L₁ ≤ a ^ 2 * D₁ := by
    linarith only [mul_le_mul_of_nonneg_left p₁ up.le, congrArg (· * D₁) e]
  have v : (2 * u - 1) * J₂ ≤ 2 * m * a * J₁ := by
    linarith only [mul_le_mul_of_nonneg_left q₂ hp.le, mul_le_mul_of_nonneg_left p₂ ha.le,
      congrArg (· * a) v₂]
  have t : u * D₁ ≤ m * J₀ := p₁.trans_eq v₁
  rw [v₀]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ 2 * m * u by positivity),
    mul_le_mul_of_nonneg_left v up.le,
    mul_le_mul_of_nonneg_left t (show 0 ≤ 2 * m * a ^ 2 by positivity),
    congrArg (· * (2 * m ^ 2 * a * D₀)) e]

end Zitter.BoundElectron
