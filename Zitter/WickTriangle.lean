/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.EuclideanAverage
import Zitter.VertexLoop

/-!
# The raw four-dimensional Wick-rotated numerator

The Euclidean time component carries i. The three spatial components enter
with lowered indices. After projecting on the Pauli channel, the quadratic
part has zero Euclidean trace. A radial regulator therefore removes the
nonconstant terms exactly, before taking its limit.
-/

noncomputable section
namespace Zitter.Vertex
open MeasureTheory Metric

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}

/-- The four coefficient matrices of the Euclidean shifted loop momentum. -/
def wickAxis (A : Fin 4 → SpinMatrix n) (j : Fin 4) :=
  if j = 0 then Complex.I • A j else -A j

def wickSlash (A : Fin 4 → SpinMatrix n) (l : FourSpace) :=
  ∑ j, (l j) • wickAxis A j

/-- Two propagator numerators and a photon contraction at a single
Euclidean loop momentum l, with a real Feynman shift c. -/
def wickTriangle (A : Fin 4 → SpinMatrix n) (m : ℝ) (p k c : Spacetime) (l : FourSpace)
    (i : Fin 4) :=
  contract A ((fermion A m (k-c) - wickSlash A l) * A i *
    (fermion A m (p-c) - wickSlash A l))

private def linearCoeff (A : Fin 4 → SpinMatrix n) (m : ℝ) (p k c : Spacetime) (j i : Fin 4) :=
  -contract A (wickAxis A j * A i * fermion A m (p-c)) -
    contract A (fermion A m (k-c) * A i * wickAxis A j)

private def quadraticCoeff (A : Fin 4 → SpinMatrix n) (s j i : Fin 4) :=
  contract A (wickAxis A j * A i * wickAxis A s)

private theorem wick_expand (A : Fin 4 → SpinMatrix n) (m : ℝ) (p k c : Spacetime) (l : FourSpace) :
    wickTriangle A m p k c l = triangle A m p k c +
      (∑ j, l j • linearCoeff A m p k c j) +
      ∑ j, ∑ s, (l j*l s) • quadraticCoeff A j s := by
  funext i
  simp only [wickTriangle, triangle, photonNumerator, linearCoeff, quadraticCoeff, wickSlash,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, sub_mul, mul_sub, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub, smul_neg,
    map_sub, map_sum, map_smul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.smul_sum, smul_smul]
  abel

private theorem axis_sign (A : Fin 4 → SpinMatrix n) (j i : Fin 4) :
    wickAxis A j * A i * wickAxis A j = -(η j • (A j * A i * A j)) := by
  fin_cases j <;> simp [wickAxis, η, smul_smul]

variable (h : Relativistic C m) (hm : m ≠ 0) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
local notation "G" => gammaOf C

include h hm

private theorem diagonal_sum : (∑ j, quadraticCoeff G j j) = (-4 : ℝ) • G := by
  funext i
  have e : (∑ j, quadraticCoeff G j j i) = -contract G (contract G (G i)) := by
    simp only [quadraticCoeff, axis_sign, map_neg, Finset.sum_neg_distrib, ← map_sum]
    rfl
  rw [Finset.sum_apply, e, contract_gamma h hm, map_smul, contract_gamma h hm, Pi.smul_apply]
  module

include hp hk

/-- The Euclidean quadratic term of the magnetic projection is trace-free. -/
private theorem trace_zero (hn : 0 < n) (ht : Q (k - p) < 0) :
    (∑ j, readShell G m p k (quadraticCoeff G j j)) = 0 := by
  have e : readShell G m p k G = 0 := by
    change pauliRead G m p k (fun i => shell G m p k (G i)) = 0
    have t := pauli_read_basis h hm hp hk hn ht 1 0
    simpa only [one_smul, zero_smul, add_zero, mul_zero] using t
  rw [← map_sum, diagonal_sum h hm, map_smul, e, smul_zero]

/-- Full four-dimensional numerator at finite cutoff. No angular moment
formula, parameter symmetrization or infinite-volume subtraction is assumed. -/
theorem wick_cancel (hn : 0 < n) (ht : Q (k - p) < 0) (x y R : ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) :
    (∫ l in ball (0 : FourSpace) R, w ‖l‖ *
        readShell G m p k (wickTriangle G m p k (center p k x y) l)) =
      (∫ l in ball (0 : FourSpace) R, w ‖l‖) * (-4 * m^2 * (1 - x - y) * (x + y)) := by
  simp only [wick_expand, map_add, map_sum, map_smul, smul_eq_mul,
    center_pauli h hm hp hk hn ht]
  exact radial_quadratic R hw _
    (fun j => readShell G m p k (linearCoeff G m p k (center p k x y) j))
    (fun j s => readShell G m p k (quadraticCoeff G j s)) (trace_zero h hm hp hk hn ht)

end Zitter.Vertex
