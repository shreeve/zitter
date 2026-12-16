/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VertexAlgebra

/-!
# The on-shell Dirac and Pauli channels

External momenta are p (incoming) and k (outgoing), with transfer q = k - p.
Multiplication by the two spin sums compares the amplitudes for all polarizations.
The magnetic basis tensor is the commutator divided by 4m. The Gordon identity
and the longitudinal cancellation are consequences of the free equation.
-/

noncomputable section
namespace Zitter.Vertex

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}

/-- Sandwich an operator between the outgoing and incoming spin sums. -/
def shell (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) :
    SpinMatrix n →ₗ[ℝ] SpinMatrix n where
  toFun X := fermion G m k * X * fermion G m p
  map_add' _ _ := by simp only [mul_add, add_mul]
  map_smul' _ _ := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

/-- The operator i σ^{μν} q_ν/(2m) in the QED vertex convention. -/
def magnetic (G : Fin 4 → SpinMatrix n) (m : ℝ) (q : Spacetime) (i : Fin 4) : SpinMatrix n :=
  (4 * m)⁻¹ • (slash G q * G i - G i * slash G q)

theorem slash_add (G : Fin 4 → SpinMatrix n) (p q : Spacetime) :
    slash G (p + q) = slash G p + slash G q := by
  simp only [slash, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

variable (h : Relativistic C m) (hm : m ≠ 0) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
local notation "G" => gammaOf C
local notation "S" => shell (gammaOf C) m p k

include h hm hp

theorem slash_fermion :
    slash G p * fermion G m p = m • fermion G m p := by
  rw [fermion, mul_add, slash_sq h hm, hp, mul_smul_comm, mul_one]
  module

theorem fermion_slash :
    fermion G m p * slash G p = m • fermion G m p := by
  rw [fermion, add_mul, slash_sq h hm, hp, smul_mul_assoc, one_mul]
  module

theorem shell_right (k : Spacetime) (X : SpinMatrix n) :
    shell G m p k (X * slash G p) = m • shell G m p k X := by
  change fermion G m k * (X * slash G p) * fermion G m p =
    m • (fermion G m k * X * fermion G m p)
  rw [mul_assoc, mul_assoc X, slash_fermion h hm hp, mul_smul_comm, mul_smul_comm, mul_assoc]

theorem shell_left (r : Spacetime) (X : SpinMatrix n) :
    shell G m r p (slash G p * X) = m • shell G m r p X := by
  change fermion G m p * (slash G p * X) * fermion G m r =
    m • (fermion G m p * X * fermion G m r)
  rw [← mul_assoc, fermion_slash h hm hp, smul_mul_assoc, smul_mul_assoc]

include hk

/-- The longitudinal current vanishes between equal-mass external legs. -/
theorem shell_transfer : S (slash G (k - p)) = 0 := by
  have a := shell_right h hm hp k 1
  have b := shell_left h hm hk p 1
  rw [one_mul] at a
  rw [mul_one] at b
  rw [slash_sub, map_sub, a, b, sub_self]

theorem transfer_left (i : Fin 4) :
    S (slash G (k - p) * G i) = (2 * m) • S (G i) - (2 * p i) • S 1 := by
  rw [slash_sub, sub_mul, map_sub, shell_left h hm hk,
    eq_sub_iff_add_eq.mpr (slash_gamma h hm p i), map_sub, map_smul, shell_right h hm hp]
  module

theorem transfer_right (i : Fin 4) :
    S (G i * slash G (k - p)) = (2 * k i) • S 1 - (2 * m) • S (G i) := by
  rw [slash_sub, mul_sub, map_sub, shell_right h hm hp,
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (slash_gamma h hm k i)),
    map_sub, map_smul, shell_left h hm hk]
  module

theorem transfer_pair (i : Fin 4) :
    S (slash G (k - p) * G i * slash G (k - p)) =
      -Q (k - p) • S (G i) := by
  rw [eq_sub_iff_add_eq.mpr (slash_gamma h hm (k - p) i), sub_mul,
    mul_assoc, slash_sq h hm, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    map_sub, map_smul, shell_transfer h hm hp hk, smul_zero, map_smul, zero_sub, neg_smul]

/-- Momentum-space Gordon identity with the factor of two fixed by the commutator. -/
theorem magnetic_gordon (i : Fin 4) :
    S (magnetic G m (k - p) i) =
      S (G i) - ((p i + k i) / (2 * m)) • S 1 := by
  rw [magnetic, map_smul, map_sub, transfer_left h hm hp hk, transfer_right h hm hp hk]
  match_scalars <;> field_simp <;> ring

end Zitter.Vertex
