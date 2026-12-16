/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VertexProjector

/-!
# Longitudinal photons and charge subtractions

For the covariant-gauge change proportional to l_α l_β, the two inverse
propagators can be exposed before any integration. On the mass shell the
trace of this magnetic contribution vanishes at every virtual momentum.
This is an algebraic Ward cancellation, with no operation on divergent integrals.
-/

noncomputable section
namespace Zitter.Vertex

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}

/-- The longitudinal numerator with photon momentum l at both ends. -/
def longitudinal (A : Fin 4 → SpinMatrix n) (m : ℝ) (p k l : Spacetime)
    (i : Fin 4) : SpinMatrix n :=
  slash A l * fermion A m (k - l) * A i * (fermion A m (p - l) * slash A l)

variable (h : Relativistic C m) (hm : m ≠ 0) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
local notation "G" => gammaOf C
local notation "S" => shell (gammaOf C) m p k

include h hm hp

private lemma ward_in (l : Spacetime) :
    fermion G m (p-l) * slash G l * fermion G m p =
      (m^2 - Q (p-l)) • fermion G m p := by
  have eq : slash G l = slash G p - slash G (p-l) := by rw [slash_sub]; abel
  rw [eq, mul_assoc, sub_mul, slash_fermion h hm hp,
    show fermion G m (p-l) = slash G (p-l) + m • (1 : SpinMatrix n) from rfl]
  simp only [mul_sub, mul_smul_comm, add_mul, smul_mul_assoc, one_mul, ← mul_assoc,
    slash_sq h hm]
  module

private lemma ward_out (l : Spacetime) :
    fermion G m p * (slash G l * fermion G m (p-l)) =
      (m^2 - Q (p-l)) • fermion G m p := by
  have eq : slash G l = slash G p - slash G (p-l) := by rw [slash_sub]; abel
  rw [eq, ← mul_assoc, mul_sub, fermion_slash h hm hp,
    show fermion G m (p-l) = slash G (p-l) + m • (1 : SpinMatrix n) from rfl]
  simp only [sub_mul, smul_mul_assoc, mul_add, mul_smul_comm, mul_one, mul_assoc,
    slash_sq h hm]
  module

include hk

/-- The longitudinal expression is exactly a Dirac term, even when
one of the original denominators vanishes. No denominator is canceled. -/
theorem ward_shell (l : Spacetime) (i : Fin 4) :
    S (longitudinal G m p k l i) =
      ((m^2 - Q (k-l)) * (m^2 - Q (p-l))) • S (G i) := by
  change fermion G m k * (_ * G i * _) * fermion G m p =
    _ • (fermion G m k * G i * fermion G m p)
  rw [← mul_assoc, ← mul_assoc (fermion G m k) _ (G i), ward_out h hm hk,
    mul_assoc _ (fermion G m (p-l) * slash G l), ward_in h hm hp,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Adding a charge counterterm, a longitudinal propagator numerator, or
both cannot change the magnetic projection. The scalar weights can be chosen
separately at every loop momentum. -/
theorem pauli_gauge (hn : 0 < n) (ht : Q (k - p) < 0) (l : Spacetime) (a b : ℝ)
    (X : Fin 4 → SpinMatrix n) :
    pauliRead G m p k (fun i => S (X i + (a • G i + b • longitudinal G m p k l i))) =
      pauliRead G m p k (fun i => S (X i)) := by
  have eq (i : Fin 4) : S (a • G i + b • longitudinal G m p k l i) =
      (a + b * ((m^2 - Q (k-l)) * (m^2 - Q (p-l)))) • S (G i) +
      (0:ℝ) • ((p i + k i) • S 1) := by
    rw [map_add, map_smul, map_smul, ward_shell h hm hp hk]
    module
  rw [show (fun i => S (X i + (a • G i + b • longitudinal G m p k l i))) =
    fun i => S (X i) + S (a • G i + b • longitudinal G m p k l i)
    from funext fun _ => map_add _ _ _, pauli_add]
  simp only [eq, pauli_read_basis h hm hp hk hn ht, mul_zero, add_zero]

end Zitter.Vertex
