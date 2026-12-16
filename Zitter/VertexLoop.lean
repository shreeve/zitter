/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VertexProjector

/-!
# Magnetic projection of the one-loop QED numerator

The internal fermions have momenta k - l and p - l. The Feynman parameters x, y
give the center l = xp + yk. Average the numerator in x, y, and use the
four-dimensional Wick-rotated angular moments at squared Euclidean radius u.
All matrix manipulations are before radial integration and charge subtraction.
-/

noncomputable section
namespace Zitter.Vertex

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}

/-- Photon momentum shift after combining the three propagators. -/
def center (p k : Spacetime) (x y : ℝ) : Spacetime := x • p + y • k

/-- The actual vertex with the two original propagator numerators. -/
def triangle (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k l : Spacetime) (i : Fin 4) :
    SpinMatrix n :=
  photonNumerator G m (k - l) (p - l) i

/-- Spherical averaging rule for a quadratic numerator after Wick rotation.
The signed second differences implement ⟨lᵃlᵇ⟩ = -u ηᵃᵇ/4 about the center.
The first moments vanish. This rule is an input to the parametric loop. -/
def angular (F : Spacetime → SpinMatrix n) (v : Spacetime) (u : ℝ) : SpinMatrix n :=
  F v - (u / 8) • ∑ j, η j • (F (v + basis j) + F (v - basis j) - (2 : ℝ) • F v)

/-- Symmetrization is permitted because the two electron lines have equal mass.
Only their Feynman parameters are swapped. -/
def averaged (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) (x y u : ℝ)
    (i : Fin 4) : SpinMatrix n :=
  (1 / 2 : ℝ) • (angular (fun l => triangle G m p k l i) (center p k x y) u +
      angular (fun l => triangle G m p k l i) (center p k y x) u)

private lemma slash_basis (A : Fin 4 → SpinMatrix n) (j : Fin 4) :
    slash A (basis j) = η j • A j := by
  simp only [slash, basis]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [ne]
  · simp

private lemma second_difference (A : Fin 4 → SpinMatrix n) (m : ℝ)
    (p k l : Spacetime) (i j : Fin 4) :
    triangle A m p k (l + basis j) i + triangle A m p k (l - basis j) i -
      (2 : ℝ) • triangle A m p k l i =
      (2 : ℝ) • contract A (A j * A i * A j) := by
  have sj : η j * η j = 1 := by fin_cases j <;> norm_num [η]
  simp only [triangle, photonNumerator, ← map_smul, ← map_add, ← map_sub]
  apply congrArg (contract A)
  have plus (r : Spacetime) : fermion A m (r - (l + basis j)) =
      fermion A m (r - l) - η j • A j := by
    rw [← sub_sub, fermion, fermion, slash_sub A (r - l), slash_basis]
    abel
  have minus (r : Spacetime) : fermion A m (r - (l - basis j)) =
      fermion A m (r - l) + η j • A j := by
    rw [sub_sub_eq_add_sub, add_sub_right_comm, fermion, fermion, slash_add, slash_basis]
    abel
  simp only [plus, minus, sub_mul, add_mul, mul_add, mul_sub, smul_mul_assoc,
    mul_smul_comm]
  match_scalars <;> nlinarith

variable (h : Relativistic C m) (hm : m ≠ 0) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
local notation "G" => gammaOf C
local notation "S" => shell (gammaOf C) m p k

include h hm

/-- The averaged quadratic loop-momentum term is purely Dirac, even before
the external spin sums. This is where a potentially divergent term drops out. -/
theorem angular_triangle (p k l : Spacetime) (u : ℝ) (i : Fin 4) :
    angular (fun v => triangle G m p k v i) l u = triangle G m p k l i - u • G i := by
  have e : (∑ j, η j • ((2 : ℝ) • contract G (G j * G i * G j))) =
      (2 : ℝ) • contract G (contract G (G i)) := by
    change _ = (2 : ℝ) • contract G (∑ j, η j • (G j * G i * G j))
    simp only [map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  simp only [angular, second_difference, e, contract_gamma h hm, map_smul]
  module

include hp hk

private lemma center_product (x y : ℝ) (i : Fin 4) :
    let z := 1 - x - y
    let v := center p k x y
    S (slash G (p - v) * G i * slash G (k - v)) =
      (z^2 * m^2 - 2 * z * m^2 * (2 - x - y) + (1-x) * (1-y) * Q (k-p)) • S (G i) +
      (2 * m * z * ((1-x) * p i + (1-y) * k i)) • S 1 := by
  intro z v
  have a : p - v = z • k - (1-x) • (k-p) := by unfold v z center; module
  have b : k - v = z • p + (1-y) • (k-p) := by unfold v z center; module
  rw [a, b, slash_add, slash_sub G (z • k), slash_smul, slash_smul, slash_smul, slash_smul]
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_sub, map_smul,
    shell_right h hm hp, transfer_pair h hm hp hk, transfer_left h hm hp hk,
    mul_assoc (slash G k), shell_left h hm hk, transfer_right h hm hp hk]
  module

/-- Both form factors in a common basis. Only the Dirac coefficient a depends
on the squared radial momentum u. -/
theorem averaged_basis (x y u : ℝ) (i : Fin 4) :
    let z := 1 - x - y
    let a := (2*z^2 + 4*z - 2)*m^2 - 2*(1-x)*(1-y)*Q (k-p) - u
    S (averaged G m p k x y u i) =
      a • S (G i) + (2*m*z*(x+y)) • ((p i + k i) • S 1) := by
  simp only [averaged, angular_triangle h hm]
  simp only [triangle, photon_reduce h hm,
    map_smul, map_add, map_sub, center_product h hm hp hk]
  simp only [center, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  module

/-- Magnetic numerator from the two virtual electron lines and the photon.
The complete trace calculation is valid at every u, without integrating
the ultraviolet divergent Dirac part. -/
theorem loop_pauli (hn : 0 < n) (ht : Q (k - p) < 0) (x y u : ℝ) :
    pauliRead G m p k (fun i => S (averaged G m p k x y u i)) =
      -4 * m^2 * (1 - x - y) * (x + y) := by
  simp only [averaged_basis h hm hp hk]
  rw [pauli_read_basis h hm hp hk hn ht]
  ring

/-- The original shifted triangle already has the magnetic coefficient.
Its extra term before symmetrization is proportional to k-p. -/
theorem center_pauli (hn : 0 < n) (ht : Q (k - p) < 0) (x y : ℝ) :
    readShell G m p k (triangle G m p k (center p k x y)) =
      -4 * m^2 * (1 - x - y) * (x + y) := by
  have e (i : Fin 4) : S (triangle G m p k (center p k x y) i) =
      S (averaged G m p k x y 0 i) + (2*m*(x-y)*(1+x+y)) • ((k i-p i) • S 1) := by
    rw [averaged_basis h hm hp hk]
    simp only [triangle, photon_reduce h hm, map_smul, map_add, map_sub, center_product h hm hp hk]
    simp only [center, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    module
  change pauliRead G m p k (fun i => S (triangle G m p k (center p k x y) i)) = _
  simp only [e, pauli_add, pauli_smul, pauli_transfer h hm hp hk, mul_zero, add_zero]
  exact loop_pauli h hm hp hk hn ht x y 0

end Zitter.Vertex
