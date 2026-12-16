/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DressedMoment
import Zitter.VertexWard

/-!
# The Ward cancellation with a complex photon response

Both the transverse scalar and the longitudinal coefficient can be
complex at finite ε. Between on-shell spin sums the longitudinal
numerator is a Dirac term. The following identities hold before
integrating either loop.
-/

noncomputable section
namespace Zitter.Dressed
open Complex Vertex Causal

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}

private def imagProbe : SpinMatrix n →ₗ[ℝ] ℝ where
  toFun X := spinTrace (I • X)
  map_add' _ _ := by simp only [smul_add, map_add]
  map_smul' r X := by rw [smul_comm I r, map_smul, RingHom.id_apply]

private lemma probe_one : imagProbe (1 : SpinMatrix n) = 0 := by
  change (Matrix.trace (I • (1 : SpinMatrix n))).re = 0
  simp

private lemma probe_comm (A B : SpinMatrix n) : imagProbe (A*B) = imagProbe (B*A) := by
  change spinTrace (I • (A*B)) = spinTrace (I • (B*A))
  rw [← smul_mul_assoc, spinTrace_comm, mul_smul_comm]

variable (h : Relativistic C m) (hm : m ≠ 0) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
local notation "G" => gammaOf C
local notation "S" => shell (gammaOf C) m p k
local notation "P" => project (gammaOf C) m p k

include h hm

private lemma probe_slash (v : Spacetime) : imagProbe (slash G v) = 0 := by
  have e := spinTrace_contract h hm (I • slash G v)
  rw [contract_complex, contract_vector h hm, smul_comm I, map_smul, smul_eq_mul] at e
  change spinTrace (I • slash G v) = 0
  linarith

private lemma probe_pair (p k : Spacetime) : imagProbe (slash G k * slash G p) = 0 := by
  have e := congrArg (fun X : SpinMatrix n => imagProbe X) (slash_sq h hm (k - p))
  rw [slash_sub, sub_mul, mul_sub, mul_sub, slash_sq h hm, slash_sq h hm, map_sub,
    map_sub, map_sub, probe_comm (slash G p)] at e
  simp only [map_smul, probe_one, smul_zero] at e
  linarith

private lemma probe_shell : imagProbe (S 1) = 0 := by
  simp only [shell, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [fermion, mul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    map_add, map_smul, probe_pair h hm p k, probe_slash h hm, probe_one, smul_zero, add_zero]

private lemma probe_gamma : imagProbe (∑ i, η i • (G i * S (G i))) = 0 := by
  have eq : (∑ i, η i • (G i * S (G i))) =
      contract G (fermion G m k) * fermion G m p := by
    change (∑ i, η i • (G i * (fermion G m k * G i * fermion G m p))) =
      (∑ i, η i • (G i * fermion G m k * G i)) * fermion G m p
    simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc]
  rw [eq, fermion, map_add, map_smul, contract_vector h hm, contract_one h hm, fermion]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_add,
    map_smul, probe_pair h hm p k, probe_slash h hm, probe_one, smul_zero, add_zero]

include hp hk

private lemma probe_sum : imagProbe (∑ i, (η i * (p i + k i)) • S (G i)) = 0 := by
  have a := shell_right h hm hp k 1
  have b := shell_left h hm hk p 1
  rw [one_mul] at a
  rw [mul_one] at b
  have e : S (slash G (p + k)) = (2*m) • S 1 := by
    rw [slash_add, map_add, a, b]
    module
  simp only [slash, Pi.add_apply, map_sum, map_smul] at e
  rw [e, map_smul, probe_shell (p := p) (k := k) h hm, smul_zero]


omit h hm hp hk in
private lemma shell_i (X : SpinMatrix n) : S (I • X) = I • S X := by
  simp only [shell, LinearMap.coe_mk, AddHom.coe_mk, mul_smul_comm, smul_mul_assoc]

private lemma imaginary_dirac (a : ℝ) :
    pauliRead G m p k (fun i => I • (a • S (G i))) = 0 := by
  have alpha (i : Fin 4) :
      η i • (G i * (I • (a • S (G i)))) = I • (a • (η i • (G i * S (G i)))) := by
    rw [mul_smul_comm, mul_smul_comm, smul_comm (η i) I, smul_comm (η i) a]
  have beta (i : Fin 4) (x : ℝ) :
      x • (I • (a • S (G i))) = I • (a • (x • S (G i))) := by
    rw [smul_comm x I, smul_comm x a]
  have t (X : SpinMatrix n) : spinTrace (I • (a • X)) = a * imagProbe X := by
    change imagProbe (a • X) = _
    rw [map_smul, smul_eq_mul]
  simp only [pauliRead, alpha, beta, ← Finset.smul_sum, t, probe_sum h hm hp hk,
    probe_gamma (p := p) (k := k) h hm, mul_zero, sub_zero, zero_div]

/-- Any real on-shell Dirac term gives zero in the full complex projector. -/
theorem charge_zero (hn : 0 < n) (ht : Q (k - p) < 0) (X : Fin 4 → SpinMatrix n)
    {a : ℝ} (e : ∀ i, S (X i) = a • S (G i)) : P X = 0 := by
  have r := pauli_read_basis h hm hp hk hn ht a 0
  simp only [zero_smul, add_zero, mul_zero] at r
  have u : (P X).re = 0 := by
    rw [project_real]
    change pauliRead G m p k (fun i => S (X i)) = 0
    simpa only [e] using r
  have v : (P (I • X)).re = 0 := by
    rw [project_real]
    change pauliRead G m p k (fun i => S (I • X i)) = 0
    simpa only [shell_i, e] using (imaginary_dirac h hm hp hk a)
  rw [map_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at v
  exact Complex.ext u v

/-- The covariant longitudinal numerator and charge counterterm vanish
for arbitrary complex coefficients at every real loop momentum. -/
theorem complex_ward (hn : 0 < n) (ht : Q (k - p) < 0) (l : Spacetime)
    (a b : ℂ) (X : Fin 4 → SpinMatrix n) :
    P (X + a • G + b • longitudinal G m p k l) = P X := by
  have g := charge_zero h hm hp hk hn ht G (a := 1) (fun _ => (one_smul ℝ _).symm)
  have w := charge_zero h hm hp hk hn ht _ (ward_shell h hm hp hk l)
  rw [map_add, map_add, map_smul, map_smul, g, w, smul_zero, smul_zero, add_zero, add_zero]


/-- Start with both tensor structures of a photon line at real
four-momentum. Any complex coefficient of the longitudinal tensor
and any Dirac counterterm give the scalar insertion used in diagram. -/
theorem tensor_insertion (hn : 0 < n) (ht : Q (k - p) < 0)
    (F : ℂ → ℂ) (V ε : ℝ) (q : Space) (x : ℝ) (a b : ℂ) :
    let l := four x q
    let z := invariant ε q x
    P ((F z - F (z - V)) • triangle G m p k l + a • G + b • longitudinal G m p k l) /
        (pole ε (Q (p-l)-m^2)*pole ε (Q (k-l)-m^2)) =
      inserted F V G m ε p k q x := by
  dsimp only
  rw [complex_ward h hm hp hk hn ht, map_smul, smul_eq_mul]
  simp only [inserted, fermions, numerator]
  ring


private lemma probe_cross :
    imagProbe (∑ i, η i • (G i * ((p i + k i) • S 1))) = 0 := by
  have e : (∑ i, η i • (G i * ((p i + k i) • S 1))) =
      slash G (p + k) * S 1 := by
    simp only [mul_smul_comm, smul_smul, slash, Pi.add_apply, Finset.sum_mul, smul_mul_assoc]
  rw [e, slash_add, add_mul, map_add]
  have e1 : imagProbe (slash G p * S 1) = 0 := by
    rw [probe_comm]
    have a : S 1 * slash G p = m • S 1 := by
      simp only [shell, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, fermion_slash h hm hp,
        mul_smul_comm]
    rw [a, map_smul, probe_shell h hm, smul_zero]
  have b : slash G k * S 1 = m • S 1 := by
    simp only [shell, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, slash_fermion h hm hk,
      smul_mul_assoc]
  rw [e1, b, map_smul, probe_shell h hm, smul_zero, add_zero]

private lemma imaginary_convection :
    pauliRead G m p k (fun i => I • ((p i + k i) • S 1)) = 0 := by
  have e (i : Fin 4) : η i • (G i * (I • ((p i + k i) • S 1))) =
      I • (η i • (G i * ((p i + k i) • S 1))) := by
    rw [mul_smul_comm, smul_comm (η i) I]
  have b (X : SpinMatrix n) : spinTrace (I • X) = imagProbe X := rfl
  have a (i : Fin 4) (x : ℝ) : x • (I • ((p i + k i) • S 1)) =
      I • (x • ((p i + k i) • S 1)) := smul_comm x I _
  simp only [pauliRead, e, a, ← Finset.smul_sum, b, probe_cross h hm hp hk]
  simp only [map_sum, map_smul, probe_shell h hm, smul_zero, Finset.sum_const_zero,
    mul_zero, sub_zero, zero_div]

/-- The full complex projector separates Dirac and Pauli amplitudes,
including arbitrary phases. -/
theorem complex_read (hn : 0 < n) (ht : Q (k - p) < 0) (a b : ℂ) :
    P (a • G + b • magnetic G m (k - p)) = b := by
  let B := magnetic G m (k - p)
  have g := charge_zero h hm hp hk hn ht G (a := 1) (fun _ => (one_smul ℝ _).symm)
  have r : (P B).re = 1 := by
    rw [project_real]
    change pauliRead G m p k (fun i => S (magnetic G m (k - p) i)) = 1
    simpa only [zero_smul, zero_add, one_smul] using pauli_read h hm hp hk hn ht 0 1
  have v : (P (I • B)).re = 0 := by
    rw [project_real]
    have e (i : Fin 4) : S (I • B i) =
        I • ((1:ℝ) • S (G i)) + (-(2*m)⁻¹ : ℝ) • (I • ((p i + k i) • S 1)) := by
      rw [shell_i, show B i = magnetic G m (k - p) i from rfl,
        magnetic_gordon h hm hp hk, smul_sub, one_smul,
        neg_smul, smul_comm _ I, smul_smul, div_eq_inv_mul, sub_eq_add_neg]
    change pauliRead G m p k (fun i => S (I • B i)) = 0
    simp only [e, pauli_add, pauli_smul, imaginary_dirac h hm hp hk,
      imaginary_convection h hm hp hk, mul_zero, add_zero]
  rw [map_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at v
  have e : P B = 1 := Complex.ext r v
  rw [map_add, map_smul, map_smul, g, e, smul_zero, zero_add, smul_eq_mul, mul_one]

end Zitter.Dressed
