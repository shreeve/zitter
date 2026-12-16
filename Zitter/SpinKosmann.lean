/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# Testing the spinorial Lie derivative

Work with the real inner product on smooth sections. D is a linear
Dirac operator, C the variable Clifford multiplication by a Killing
field. Only the Leibniz, Clifford, Kosmann and Green identities at
the tested sections are needed. Bundle geometry remains external.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Derive the tested charge identity. X is the eigenspinor,
w = iX, W = ∇_K X, v = iX/ρ and Z is the derivative correction
in Dv. Y i is the i-th covariant derivative of X and H i the
Clifford action of the i-th derivative of K on X. The two sums
represent the Dirac operator and the Kosmann spin term. -/
theorem kosmann_pairing {n : ℕ} (D C : V →ₗ[ℝ] V)
    (c : Fin n → V →ₗ[ℝ] V) (X w W v Z : V) (Y H : Fin n → V)
    {d q : ℝ}
    (he : ∑ i, c i (Y i) = d • X)
    (hp : D (C X) = ∑ i, c i (H i + C (Y i)))
    (ha : (∑ i, (c i (C (Y i)) + C (c i (Y i)))) = (-2 : ℝ) • W)
    (hk : (4 * q) • w = (4 : ℝ) • W - ∑ i, c i (H i))
    (hg : inner ℝ v (D (C X)) = inner ℝ (D v) (C X))
    (hv : D v = d • v - Z) :
    2 * inner ℝ v W - inner ℝ ((2 * d) • v - Z) (C X) =
      4 * q * inner ℝ v w := by
  rw [Finset.sum_add_distrib, ← map_sum, he, map_smul] at ha
  simp only [map_add, Finset.sum_add_distrib] at hp
  have h : (4 * q) • w = (2 : ℝ) • W - (D (C X) + d • C X) := by
    rw [hk, hp, add_assoc, ha]
    module
  have h1 := congrArg (inner ℝ v) h
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hg, hv, inner_sub_left, real_inner_smul_left] at h1
  rw [inner_sub_left, real_inner_smul_left]
  linarith

end Zitter.MassScale
