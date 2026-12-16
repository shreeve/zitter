/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VertexShell

/-!
# A nonsingular way to read the Pauli coefficient at spacelike transfer

Apply two independent traces to the spin sums at q² < 0, before taking the static limit.
The traces distinguish Dirac and Pauli terms in every nonempty representation. At
q = 0 the two terms cannot be distinguished by simply evaluating the vertex there.
-/

noncomputable section
namespace Zitter.Vertex

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}

/-- Real part of the spin trace. -/
def spinTrace : SpinMatrix n →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ)

lemma spinTrace_one : spinTrace (1 : SpinMatrix n) = (n : ℝ) := by
  change (Matrix.trace (1 : SpinMatrix n)).re = _
  simp

lemma spinTrace_comm (A B : SpinMatrix n) : spinTrace (A * B) = spinTrace (B * A) := by
  change (A * B).trace.re = (B * A).trace.re
  rw [Matrix.trace_mul_comm]

/-- Projection using the real traces with γ and p + k. Its input already includes
the two external spin sums. Only used at nonzero spacelike transfer. -/
def pauliRead (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime)
    (X : Fin 4 → SpinMatrix n) : ℝ :=
  let t := Q (k - p)
  let s := 4 * m^2 - t
  let a := spinTrace (∑ i, η i • (G i * X i))
  let b := spinTrace (∑ i, (η i * (p i + k i)) • X i)
  (-4) * m * ((2 * m^2 + t) * b - m * s * a) / (n * t * s^2)

theorem pauli_add (A : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime)
    (X Y : Fin 4 → SpinMatrix n) :
    pauliRead A m p k (fun i => X i + Y i) = pauliRead A m p k X + pauliRead A m p k Y := by
  simp only [pauliRead, mul_add, smul_add, Finset.sum_add_distrib, map_add]
  ring

theorem pauli_smul (A : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime)
    (X : Fin 4 → SpinMatrix n) (u : ℝ) :
    pauliRead A m p k (fun i => u • X i) = u * pauliRead A m p k X := by
  have e (a : ℝ) (Y : SpinMatrix n) : a • u • Y = u • a • Y := smul_comm _ _ _
  simp only [pauliRead, mul_smul_comm, e, ← Finset.smul_sum, map_smul, smul_eq_mul]
  ring

/-- Apply the physical spin sums and the magnetic projection in one real-linear map. -/
def readShell (A : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) :
    (Fin 4 → SpinMatrix n) →ₗ[ℝ] ℝ where
  toFun X := pauliRead A m p k (fun i => shell A m p k (X i))
  map_add' X Y := by simp only [Pi.add_apply, map_add, pauli_add]
  map_smul' c X := by
    simp only [Pi.smul_apply, map_smul, pauli_smul, RingHom.id_apply, smul_eq_mul]

variable (h : Relativistic C m) (hm : m ≠ 0) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
local notation "G" => gammaOf C
local notation "S" => shell (gammaOf C) m p k

include h hm

lemma spinTrace_contract (X : SpinMatrix n) : spinTrace (contract G X) = 4 * spinTrace X := by
  have cyc (i : Fin 4) : spinTrace (G i * X * G i) = spinTrace (G i * G i * X) := by
    rw [spinTrace_comm, ← mul_assoc]
  have e := congrArg (fun Y => spinTrace (Y * X)) (contract_one h hm)
  change spinTrace ((∑ i, η i • (G i * 1 * G i)) * X) = spinTrace (((4 : ℝ) • 1) * X) at e
  change spinTrace (∑ i, η i • (G i * X * G i)) = _
  simp only [mul_one, Finset.sum_mul, smul_mul_assoc, one_mul, map_sum, map_smul,
    smul_eq_mul, cyc] at e ⊢
  exact e

private lemma tr_slash (p : Spacetime) : spinTrace (slash G p) = 0 := by
  have e := spinTrace_contract h hm (slash G p)
  rw [contract_vector h hm, map_smul, smul_eq_mul] at e
  linarith

include hp hk

private lemma tr_pair : spinTrace (slash G k * slash G p) = (m^2 - Q (k - p) / 2) * n := by
  have e := congrArg (fun X : SpinMatrix n => spinTrace X) (slash_sq h hm (k - p))
  rw [slash_sub, sub_mul, mul_sub, mul_sub, slash_sq h hm, slash_sq h hm,
    hk, hp, map_sub, map_sub, map_sub, spinTrace_comm (slash G p), map_smul, map_smul,
    spinTrace_one, smul_eq_mul, smul_eq_mul] at e
  linarith

private lemma tr_shell : spinTrace (S 1) = (4 * m^2 - Q (k - p)) * n / 2 := by
  change spinTrace (fermion G m k * 1 * fermion G m p) = _
  simp only [fermion, mul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    map_add, map_smul, tr_pair h hm hp hk, tr_slash h hm, spinTrace_one, smul_eq_mul]
  ring

private lemma probe_gamma :
    spinTrace (∑ i, η i • (G i * S (G i))) = (2 * m^2 + Q (k - p)) * n := by
  have eq : (∑ i, η i • (G i * S (G i))) =
      contract G (fermion G m k) * fermion G m p := by
    change (∑ i, η i • (G i * (fermion G m k * G i * fermion G m p))) =
      (∑ i, η i • (G i * fermion G m k * G i)) * fermion G m p
    simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc]
  rw [eq, fermion, map_add, map_smul, contract_vector h hm, contract_one h hm, fermion]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_add,
    map_smul, tr_pair h hm hp hk, tr_slash h hm, spinTrace_one, smul_eq_mul]
  ring

private lemma shell_sum : S (slash G (p + k)) = (2 * m) • S 1 := by
  have a := shell_right h hm hp k 1
  have b := shell_left h hm hk p 1
  rw [one_mul] at a
  rw [mul_one] at b
  rw [slash_add, map_add, a, b]
  module

private lemma probe_sum :
    spinTrace (∑ i, (η i * (p i + k i)) • S (G i)) = m * (4 * m^2 - Q (k - p)) * n := by
  have e := shell_sum h hm hp hk
  simp only [slash, Pi.add_apply, map_sum, map_smul] at e
  rw [e, map_smul, smul_eq_mul, tr_shell h hm hp hk]
  ring

private lemma probe_cross :
    spinTrace (∑ i, η i • (G i * ((p i + k i) • S 1))) =
      m * (4 * m^2 - Q (k - p)) * n := by
  have e : (∑ i, η i • (G i * ((p i + k i) • S 1))) =
      slash G (p + k) * S 1 := by
    simp only [mul_smul_comm, smul_smul, slash, Pi.add_apply, Finset.sum_mul, smul_mul_assoc]
  rw [e]
  have w : spinTrace (slash G (p + k) * S 1) = spinTrace (S (slash G (p + k))) := by
    change spinTrace (slash G (p + k) * (fermion G m k * 1 * fermion G m p)) =
      spinTrace (fermion G m k * slash G (p + k) * fermion G m p)
    rw [mul_one, slash_add, add_mul, map_add, spinTrace_comm (slash G p), mul_assoc,
      fermion_slash h hm hp, mul_smul_comm, map_smul, ← mul_assoc,
      slash_fermion h hm hk, smul_mul_assoc, map_smul, mul_add, add_mul,
      fermion_slash h hm hk, smul_mul_assoc, mul_assoc, slash_fermion h hm hp,
      mul_smul_comm, map_add, map_smul]
  rw [w, shell_sum h hm hp hk, map_smul, smul_eq_mul, tr_shell h hm hp hk]
  ring

private lemma probe_square :
    spinTrace (∑ i, (η i * (p i + k i)) • ((p i + k i) • S 1)) =
      (4 * m^2 - Q (k - p))^2 * n / 2 := by
  have sum : (∑ i, η i * (p i + k i) * (p i + k i)) = 4 * m^2 - Q (k - p) := by
    simp only [Fin.sum_univ_four, η, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Q_apply, Pi.sub_apply] at hp hk ⊢
    linear_combination 2 * hp + 2 * hk
  simp only [smul_smul, ← Finset.sum_smul, sum, map_smul, smul_eq_mul, tr_shell h hm hp hk]
  ring

/-- The projector kills a pure Dirac term and assigns -2mb to a convection
term b (p + k). Both claims follow from traces of the actual matrices. -/
theorem pauli_read_basis (hn : 0 < n) (ht : Q (k - p) < 0) (a b : ℝ) :
    pauliRead G m p k (fun i => a • S (G i) + b • ((p i + k i) • S 1)) = -2 * m * b := by
  let V := fun i : Fin 4 => (p i + k i) • S 1
  have dist (i : Fin 4) (d : ℝ) :
      d • (a • S (G i) + b • V i) = a • d • S (G i) + b • d • V i := by module
  have prod (i : Fin 4) :
      η i • (G i * (a • S (G i) + b • V i)) =
        a • η i • (G i * S (G i)) + b • η i • (G i * V i) := by
    rw [mul_add, mul_smul_comm, mul_smul_comm]
    module
  change pauliRead G m p k (fun i => a • S (G i) + b • V i) = _
  simp only [pauliRead, prod, dist, Finset.sum_add_distrib, ← Finset.smul_sum,
    map_add, map_smul, smul_eq_mul]
  unfold V
  rw [probe_gamma h hm hp hk, probe_cross h hm hp hk, probe_sum h hm hp hk,
      probe_square h hm hp hk]
  have hs : 0 < 4 * m^2 - Q (k - p) := by nlinarith
  have nt : (n : ℝ) ≠ 0 := by positivity
  have nz := ht.ne
  field_simp
  ring

/-- Recovery theorem for any Dirac and Pauli amplitudes, at spacelike transfer.
No decomposition is assumed in the definition of the projector. -/
theorem pauli_read (hn : 0 < n) (ht : Q (k - p) < 0) (a b : ℝ) :
    pauliRead G m p k (fun i => S (a • G i + b • magnetic G m (k - p) i)) = b := by
  have eq (i : Fin 4) : S (a • G i + b • magnetic G m (k - p) i) =
      (a + b) • S (G i) + (-(b / (2*m))) • ((p i + k i) • S 1) := by
    rw [map_add, map_smul, map_smul, magnetic_gordon h hm hp hk]
    module
  simp only [eq]
  rw [pauli_read_basis h hm hp hk hn ht]
  field_simp

omit h hm hp hk in
/-- Substituting q = 0 too early discards even a unit Pauli term. -/
theorem static_tensor_zero (A : Fin 4 → SpinMatrix n) (m : ℝ) (i : Fin 4) :
    magnetic A m 0 i = 0 := by
  simp [magnetic, slash]

/-- Transverse spin sum for creation of a fermion-antifermion pair.
The minus sign contracts with the negative metric. -/
def pairTrace (A : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) : ℝ :=
  -spinTrace (∑ i, η i • (A i * (fermion A m k * A i * fermion A (-m) p)))

omit h hm hp hk in
private lemma crossed (A : Fin 4 → SpinMatrix n) (m : ℝ) (p : Spacetime) :
    fermion A m (-p) = -fermion A (-m) p := by
  simp [fermion, slash, mul_neg, neg_smul, Finset.sum_neg_distrib, add_comm]

omit h hm hp hk in
private lemma opposite_norm (p : Spacetime) : Q (-p) = Q p := by simp [Q_apply]

/-- Crossing the incoming leg gives the particle-antiparticle trace.
For four Dirac components this is 4 (s + 2m²) with s = (k+p)². -/
theorem pair_trace :
    pairTrace G m p k = (2*m^2 + Q (k+p))*n := by
  have e := probe_gamma h hm (show Q (-p) = m^2 by rw [opposite_norm, hp]) hk
  rw [sub_neg_eq_add] at e
  rw [← e, pairTrace]
  simp only [shell, LinearMap.coe_mk, AddHom.coe_mk, crossed G m p, mul_neg,
    smul_neg, Finset.sum_neg_distrib, map_neg]

/-- The pair current is transverse, so contraction with the longitudinal
part of the massive-vector polarization sum gives zero. -/
theorem pair_transverse :
    fermion G m k * slash G (k+p) * fermion G (-m) p = 0 := by
  have e := shell_transfer h hm (show Q (-p) = m^2 by rw [opposite_norm, hp]) hk
  change fermion G m k * slash G (k - -p) * fermion G m (-p) = 0 at e
  rwa [sub_neg_eq_add, crossed G m p, mul_neg, neg_eq_zero] at e

/-- A current along the momentum transfer is invisible to both magnetic
traces. No interchange of Feynman parameters is required. -/
theorem pauli_transfer :
    pauliRead G m p k (fun i => (k i - p i) • S 1) = 0 := by
  have a : (∑ i, η i • (G i * ((k i - p i) • S 1))) = slash G (k - p) * S 1 := by
    simp only [slash, Pi.sub_apply, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  have b : (∑ i, (η i * (p i + k i)) * (k i - p i)) = 0 := by
    simp only [Fin.sum_univ_four, η, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Q_apply] at hp hk ⊢
    linear_combination hk - hp
  have e : spinTrace (slash G (k - p) * S 1) = 0 := by
    change spinTrace (slash G (k - p) * (fermion G m k * 1 * fermion G m p)) = _
    rw [mul_one, ← mul_assoc, spinTrace_comm, ← mul_assoc]
    change spinTrace (shell G m k p (slash G (k - p))) = _
    rw [show slash G (k-p) = -slash G (p-k) by rw [slash_sub, slash_sub, neg_sub],
      map_neg, shell_transfer h hm hk hp, neg_zero, map_zero]
  rw [pauliRead]
  simp only [a, e, smul_smul, ← Finset.sum_smul, b, zero_smul, map_zero]
  ring

end Zitter.Vertex
