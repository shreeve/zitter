/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Minkowski

/-!
# Dirac's linearization of the free relativistic energy

Independent of spacetime algebra. In units c = 1, fix one mass m ≠ 0. Take an arbitrary
constant-coefficient first-order Hamiltonian on n complex components. Its constant term
can always be written mβ. Require modes on the relativistic mass shell to span the
amplitude space at each momentum. Neither the matrix size nor any Clifford relation is prescribed.
-/

noncomputable section

namespace Zitter

abbrev SpinMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ}

/-- Affine momentum dependence (the first-order ansatz). C₀ = β and Cᵢ₊₁ = αᵢ. -/
def freeHamiltonian (C : Fin 4 → SpinMatrix n) (m : ℝ) (p : Fin 3 → ℝ) : SpinMatrix n :=
  m • C 0 + ∑ i, p i • C i.succ

/-- The relativistic dispersion relation as an operator identity for every real momentum.
This demands more than the existence of one state on the mass shell. -/
def Relativistic (C : Fin 4 → SpinMatrix n) (m : ℝ) : Prop :=
  ∀ p, freeHamiltonian C m p * freeHamiltonian C m p = (m ^ 2 + ∑ i, p i ^ 2) • (1 : SpinMatrix n)

/-- At each momentum the energy modes satisfying E² = m² + |p|² span the amplitude
space. This is the physical completeness assumption. No orthogonality is required. -/
def OnShellModes (C : Fin 4 → SpinMatrix n) (m : ℝ) : Prop :=
  ∀ p, Submodule.span ℂ {v : Fin n → ℂ | ∃ E : ℝ,
    E ^ 2 = m ^ 2 + ∑ i, p i ^ 2 ∧ (freeHamiltonian C m p).mulVec v = E • v} = ⊤

/-- At nonzero mass the operator identity is equivalent to completeness of the on-shell
modes. For the reverse direction split v using Hv ± Ev. -/
theorem onShellModes_iff (hm : m ≠ 0) : OnShellModes C m ↔ Relativistic C m := by
  constructor
  · intro h p
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext_on (h p)
    rintro v ⟨E, he, hv⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_smul, hv, smul_smul, ← pow_two, he, Matrix.smul_mulVec, Matrix.one_mulVec]
  · intro h p
    let H := freeHamiltonian C m p
    let E := Real.sqrt (m ^ 2 + ∑ i, p i ^ 2)
    have pos : 0 < m ^ 2 + ∑ i, p i ^ 2 := by positivity
    have sq : E ^ 2 = m ^ 2 + ∑ i, p i ^ 2 := Real.sq_sqrt pos.le
    have nz : 2 * E ≠ 0 := (mul_pos (by norm_num) (Real.sqrt_pos.mpr pos)).ne'
    apply top_unique
    intro v _
    have hh : H.mulVec (H.mulVec v) = E ^ 2 • v := by
      rw [Matrix.mulVec_mulVec, show H * H = _ from h p, Matrix.smul_mulVec, Matrix.one_mulVec, sq]
    let S := {w : Fin n → ℂ | ∃ e : ℝ, e ^ 2 = m ^ 2 + ∑ i, p i ^ 2 ∧ H.mulVec w = e • w}
    have plus : H.mulVec v + E • v ∈ S := by
      refine ⟨E, sq, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hh]
      module
    have minus : H.mulVec v - E • v ∈ S := by
      refine ⟨-E, by rw [neg_sq, sq], ?_⟩
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hh]
      module
    have mem := (Submodule.span ℂ S).sub_mem (Submodule.subset_span plus)
      (Submodule.subset_span minus)
    have e : H.mulVec v + E • v - (H.mulVec v - E • v) = (2 * E) • v := by module
    rw [e] at mem
    simpa only [inv_smul_smul₀ nz] using (Submodule.span ℂ S).smul_of_tower_mem ((2 * E)⁻¹) mem

/-- The four Hamiltonian coefficients are pairwise anticommuting involutions. -/
structure DiracRelations (C : Fin 4 → SpinMatrix n) : Prop where
  square : ∀ i, C i * C i = 1
  anti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)

/-- Necessity at a single nonzero mass. Evaluate at rest, opposite unit momenta,
and sums of two unit momenta to isolate the constant, linear and mixed terms. -/
theorem Relativistic.relations (h : Relativistic C m) (hm : m ≠ 0) : DiracRelations C := by
  have b : C 0 * C 0 = 1 := by
    apply smul_right_injective (SpinMatrix n) (pow_ne_zero 2 hm)
    simpa [freeHamiltonian, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two] using h 0
  have axis (i : Fin 3) :
      C i.succ * C i.succ = 1 ∧ C 0 * C i.succ = -(C i.succ * C 0) := by
    have hp := h (Pi.single i 1)
    have hn := h (-Pi.single i 1)
    simp [freeHamiltonian, Pi.single_apply, ite_smul, add_mul, mul_add, b] at hp hn
    constructor
    · linear_combination (norm := module) (1/2 : ℝ) • hp + (1/2 : ℝ) • hn
    · apply smul_right_injective (SpinMatrix n) hm
      linear_combination (norm := module) (1/2 : ℝ) • hp - (1/2 : ℝ) • hn
  have cross (i j : Fin 3) (hij : i ≠ j) : C i.succ * C j.succ = -(C j.succ * C i.succ) := by
    have hp := h (Pi.single i 1 + Pi.single j 1)
    simp [freeHamiltonian, Pi.single_apply, add_smul, ite_smul, add_sq, Finset.sum_add_distrib,
      add_mul, mul_add, b, (axis i).1, (axis j).1,
      (axis i).2, (axis j).2, Ne.symm hij] at hp
    linear_combination (norm := module) hp
  constructor
  · exact Fin.cases b fun i => (axis i).1
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun hne => (hne rfl).elim
    · exact fun _ => (axis _).2
    · exact fun _ => neg_eq_iff_eq_neg.mp (axis _).2.symm
    · exact fun hne => cross _ _ (mt (congrArg Fin.succ) hne)

/-- Sufficiency, including the massless specialization. -/
theorem DiracRelations.relativistic (h : DiracRelations C) (m : ℝ) : Relativistic C m := by
  intro p
  simp only [freeHamiltonian, Fin.sum_univ_three, show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h.square,
    h.anti 0 1 (by decide), h.anti 0 2 (by decide), h.anti 0 3 (by decide),
    h.anti 1 2 (by decide), h.anti 1 3 (by decide), h.anti 2 3 (by decide)]
  module

/-! ## Why four components? -/

private theorem trace_anti {A B : SpinMatrix n} (s : A * A = 1) (h : A * B = -(B * A)) :
    B.trace = 0 := by
  have e := Matrix.trace_mul_cycle A B A
  rw [s, one_mul, h, neg_mul, mul_assoc, s, mul_one, Matrix.trace_neg] at e
  linear_combination -e / 2

/-- The number of components is a multiple of four. The simultaneous +1 projection of
β and iα₁α₂ has trace n/4, which is the dimension of its range. -/
theorem Relativistic.four_dvd (h : Relativistic C m) (hm : m ≠ 0) : 4 ∣ n := by
  have r := h.relations hm
  let X := Complex.I • (C 1 * C 2)
  have xs : X * X = 1 := by
    unfold X
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul,
      ← mul_assoc, mul_assoc (C 1), r.anti 2 1 (by decide), mul_neg, neg_mul, neg_neg,
      ← mul_assoc, r.square, one_mul, r.square]
  have comm (i : Fin 4) (hi : i ≠ 1) (hj : i ≠ 2) : C i * X = X * C i := by
    unfold X
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, r.anti _ _ hi, neg_mul, mul_assoc,
      r.anti _ _ hj, mul_neg, neg_neg, mul_assoc]
  have tx : X.trace = 0 := by
    apply trace_anti (r.square 1)
    unfold X
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc (C 1) (C 2), r.anti 2 1 (by decide),
      mul_neg, smul_neg, neg_neg]
  have tb := trace_anti (r.square 3) (r.anti 3 0 (by decide))
  have tbx : (C 0 * X).trace = 0 := by
    apply trace_anti (r.square 3)
    rw [← mul_assoc, r.anti 3 0 (by decide), neg_mul, mul_assoc, comm 3 (by decide) (by decide),
      mul_assoc]
  let P := (1/4 : ℂ) • ((1 + C 0) * (1 + X))
  have idem : P * P = P := by
    have swap : (1 + X) * (1 + C 0) = (1 + C 0) * (1 + X) := by
      simp only [add_mul, mul_add, mul_one, one_mul, comm 0 (by decide) (by decide)]
      abel
    unfold P
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc (1 + C 0), ← mul_assoc (1 + X), swap,
      ← mul_assoc, ← mul_assoc, mul_assoc _ (1 + X) (1 + X)]
    simp only [add_mul, mul_add, mul_one, one_mul, xs, r.square]
    module
  have hp : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin ∘ₗ P.mulVecLin = _
    rw [← Matrix.mulVecLin_mul, idem]
  have tr := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hp).trace
  rw [Matrix.trace_mulVecLin_eq] at tr
  simp only [P, Matrix.trace_smul, add_mul, mul_add, one_mul, mul_one, Matrix.trace_add,
    Matrix.trace_one, Fintype.card_fin, tb, tx, tbx, add_zero, smul_eq_mul] at tr
  refine ⟨Module.finrank ℂ (LinearMap.range P.mulVecLin), ?_⟩
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linear_combination 4 * tr

/-- Recover the contravariant matrices γ⁰ = β, γⁱ = βαⁱ. -/
def gammaOf (C : Fin 4 → SpinMatrix n) : Fin 4 → SpinMatrix n :=
  Fin.cases (C 0) fun i => C 0 * C i.succ

private theorem sandwich (r : DiracRelations C) (i : Fin 3) :
    C 0 * C i.succ * C 0 = -C i.succ := by
  rw [mul_assoc, r.anti _ 0 (Fin.succ_ne_zero i), mul_neg, ← mul_assoc, r.square, one_mul]

/-- The Minkowski Clifford relations follow from relativistic dispersion at nonzero mass. -/
theorem Relativistic.clifford (h : Relativistic C m) (hm : m ≠ 0) (μ ν : Fin 4) :
    gammaOf C μ * gammaOf C ν + gammaOf C ν * gammaOf C μ =
      (if μ = ν then 2 * η μ else 0) • (1 : SpinMatrix n) := by
  have r := h.relations hm
  have two (i : Fin 3) : η i.succ = -1 := by fin_cases i <;> rfl
  cases μ using Fin.cases <;> cases ν using Fin.cases
  · simp [gammaOf, η, r.square, two_smul]
  · simp [gammaOf, ← mul_assoc, sandwich r, r.square, Ne.symm (Fin.succ_ne_zero _)]
  · simp [gammaOf, ← mul_assoc, sandwich r, r.square]
  · rename_i i j
    simp only [gammaOf, Fin.cases_succ, ← mul_assoc, sandwich r, neg_mul, Fin.succ_inj, two]
    by_cases e : i = j
    · subst j; simp [r.square, two_smul]
    · simp [e, r.anti i.succ j.succ (mt Fin.succ_inj.mp e)]

/-- Quantum input: E acts by iħ ∂₀ and pᵢ by −iħ ∂ᵢ in EΨ = H(p)Ψ.
Derivatives must exist in all four coordinate directions. -/
def HamiltonianEvolution (C : Fin 4 → SpinMatrix n) (m ħ : ℝ)
    (Ψ : Spacetime → Fin n → ℂ) : Prop :=
  ∀ x, ∃ D : Fin 4 → (Fin n → ℂ), (∀ μ, HasDerivAt (fun t : ℝ => Ψ (x + t • basis μ)) (D μ) 0) ∧
    Complex.I • ħ • D 0 = m • (C 0).mulVec (Ψ x) -
      Complex.I • ħ • ∑ i : Fin 3, (C i.succ).mulVec (D i.succ)

/-- Free Dirac equation for a specified family of contravariant matrices. -/
def DiracEquation (G : Fin 4 → SpinMatrix n) (m ħ : ℝ) (Ψ : Spacetime → Fin n → ℂ) : Prop :=
  ∀ x, ∃ D : Fin 4 → (Fin n → ℂ), (∀ μ, HasDerivAt (fun t : ℝ => Ψ (x + t • basis μ)) (D μ) 0) ∧
    Complex.I • ħ • ∑ μ, (G μ).mulVec (D μ) = m • Ψ x

/-- For a first-order Hamiltonian obeying relativistic dispersion, the quantum substitution
gives exactly the free Dirac equation with the matrices of `Relativistic.clifford`.
Multiplication by β is its own inverse. No division by ħ is needed. -/
theorem Relativistic.dirac_iff (h : Relativistic C m) (hm : m ≠ 0) (ħ : ℝ)
    (Ψ : Spacetime → Fin n → ℂ) :
    HamiltonianEvolution C m ħ Ψ ↔ DiracEquation (gammaOf C) m ħ Ψ := by
  have sq := (h.relations hm).square 0
  have inj : Function.Injective (C 0).mulVec := by
    intro v w e
    simpa [Matrix.mulVec_mulVec, sq] using congrArg (C 0).mulVec e
  unfold HamiltonianEvolution DiracEquation
  refine forall_congr' fun x => exists_congr fun D => and_congr_right fun _ => ?_
  rw [eq_sub_iff_add_eq, ← inj.eq_iff, Fin.sum_univ_succ (n := 3)]
  simp only [gammaOf, Fin.cases_zero, Fin.cases_succ, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_sum, Matrix.mulVec_mulVec, sq, Matrix.one_mulVec, smul_add]

/-- A one-component Hamiltonian cannot meet the massive dispersion requirement. -/
theorem scalar_not_relativistic (hm : m ≠ 0) (A : Fin 4 → SpinMatrix 1) :
    ¬ Relativistic A m := fun h => (by decide : ¬ 4 ∣ 1) (h.four_dvd hm)

/-- From a complete set of relativistic energy modes at every momentum, the first-order
ansatz and the quantum substitution give a Dirac equation on at least four components.
The component count excludes the empty amplitude space. -/
theorem derive_free_dirac (hn : 0 < n) (hm : m ≠ 0) (h : OnShellModes C m) (ħ : ℝ) :
    4 ≤ n ∧ (∀ μ ν, gammaOf C μ * gammaOf C ν + gammaOf C ν * gammaOf C μ =
      (if μ = ν then 2 * η μ else 0) • (1 : SpinMatrix n)) ∧
    ∀ Ψ, HamiltonianEvolution C m ħ Ψ ↔ DiracEquation (gammaOf C) m ħ Ψ := by
  have hr := (onShellModes_iff hm).mp h
  exact ⟨Nat.le_of_dvd hn (hr.four_dvd hm), hr.clifford hm, hr.dirac_iff hm ħ⟩

/-- The standard Dirac–Pauli matrices `γ̂₀ = diag(1, 1, −1, −1)`, `γ̂ₖ = [[0, σₖ], [−σₖ, 0]]`. -/
def γhat : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]]

/-- The reciprocal matrices `γ̂^μ = η_μμ γ̂_μ`. -/
def γhatUp (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := η μ • γhat μ

/-- The free matrix Dirac equation `iħ γ̂^μ ∂_μ Ψ = m Ψ` for a column spinor field `Ψ`. -/
def DiracMatrix (m ħ : ℝ) (Ψ : Spacetime → (Fin 4 → ℂ)) : Prop :=
  DiracEquation γhatUp m ħ Ψ

/-- A four-component realization. The signs of αᵢ match the raised spatial indices
in this project's convention. -/
def standardCoeffs : Fin 4 → SpinMatrix 4 :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 0, 0, -1; 0, 0, -1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, Complex.I; 0, 0, -Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0],
    !![0, 0, -1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, 1, 0, 0]]

set_option maxHeartbeats 2000000 in
-- Check the entries of all four squares and twelve ordered pairs.
theorem standard_relations : DiracRelations standardCoeffs := by
  constructor
  · intro i
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [standardCoeffs, Matrix.mul_apply, Fin.sum_univ_four]
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim |
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [standardCoeffs, Matrix.mul_apply, Fin.sum_univ_four]

theorem standard_relativistic (m : ℝ) : Relativistic standardCoeffs m :=
  standard_relations.relativistic m

/-- The nonzero mass restriction matters. At zero mass the dispersion law cannot
constrain β, so even replacing it by zero leaves that law unchanged. -/
theorem massless_beta_free :
    ∃ A : Fin 4 → SpinMatrix 4, Relativistic A 0 ∧ ¬ DiracRelations A := by
  let A : Fin 4 → SpinMatrix 4 := Fin.cases 0 fun i => standardCoeffs i.succ
  refine ⟨A, ?_, ?_⟩
  · intro p
    simpa [freeHamiltonian, A] using standard_relativistic 0 p
  · intro r
    have bad : (0 : SpinMatrix 4) = 1 := by simpa [A] using r.square 0
    exact zero_ne_one bad

set_option maxHeartbeats 800000 in
-- Entrywise comparison of the four explicit 4 by 4 matrices.
theorem gammaOf_standard : gammaOf standardCoeffs = γhatUp := by
  funext i
  cases i using Fin.cases
  · simp [gammaOf, standardCoeffs, γhatUp, γhat, η]
  · rename_i j
    simp only [gammaOf, Fin.cases_succ]
    fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [standardCoeffs, γhatUp, γhat, η, Matrix.mul_apply, Fin.sum_univ_four]

/-- The free equation used throughout the project follows in this representation. -/
theorem standard_dirac_iff (hm : m ≠ 0) (ħ : ℝ) (Ψ : Spacetime → Fin 4 → ℂ) :
    HamiltonianEvolution standardCoeffs m ħ Ψ ↔ DiracMatrix m ħ Ψ := by
  have h := (standard_relativistic m).dirac_iff hm ħ Ψ
  rw [gammaOf_standard] at h
  exact h

/-! ## Check the quantum substitution on plane waves -/

variable {ħ : ℝ}

/-- A column wave with covector k = (E, −p). -/
def columnWave (k : Fin 4 → ℝ) (ħ : ℝ) (v : Fin n → ℂ) (x : Spacetime) : Fin n → ℂ :=
  Complex.exp ((-Complex.I / ħ) * ↑(∑ μ, k μ * x μ)) • v

/-- Directional derivative and momentum of a matrix plane wave for nonzero Planck constant. -/
theorem column_deriv (k : Fin 4 → ℝ) (hħ : ħ ≠ 0) (v : Fin n → ℂ)
    (x : Spacetime) (μ : Fin 4) :
    ∃ d, HasDerivAt (fun t : ℝ => columnWave k ħ v (x + t • basis μ)) d 0 ∧
      Complex.I • ħ • d = k μ • columnWave k ħ v x := by
  have phase : HasDerivAt (fun t : ℝ => ∑ i, k i * (x + t • basis μ) i) (k μ) 0 := by
    have e (t : ℝ) : ∑ i, k i * (x + t • basis μ) i = (∑ i, k i * x i) + k μ * t := by
      simp [basis, Pi.single_apply, mul_add, Finset.sum_add_distrib]
    simp_rw [e]
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (k μ)).const_add (∑ i, k i * x i))
  refine ⟨_, ((phase.ofReal_comp.const_mul (-Complex.I / ħ)).cexp.smul_const v), ?_⟩
  simp only [columnWave, zero_smul, add_zero, ← Complex.coe_smul, smul_smul]
  congr 1
  field_simp
  ring_nf
  simp [Complex.I_sq]

/-- Direct check of the quantum substitution on arbitrary plane waves, including p ≠ 0. -/
theorem columnWave_iff (C : Fin 4 → SpinMatrix n) (m E : ℝ) (p : Fin 3 → ℝ)
    (hħ : ħ ≠ 0) (v : Fin n → ℂ) :
    HamiltonianEvolution C m ħ (columnWave (Fin.cons E (-p)) ħ v) ↔
      E • v = (freeHamiltonian C m p).mulVec v := by
  let k : Fin 4 → ℝ := Fin.cons E (-p)
  let Ψ := columnWave k ħ v
  have point (x : Spacetime) (D : Fin 4 → Fin n → ℂ)
      (d : ∀ μ, HasDerivAt (fun t : ℝ => Ψ (x + t • basis μ)) (D μ) 0) :
      (Complex.I • ħ • D 0 = m • (C 0).mulVec (Ψ x) -
        Complex.I • ħ • ∑ i : Fin 3, (C i.succ).mulVec (D i.succ)) ↔
        E • Ψ x = (freeHamiltonian C m p).mulVec (Ψ x) := by
    have de (μ : Fin 4) : Complex.I • ħ • D μ = k μ • Ψ x := by
      obtain ⟨a, ha, eq⟩ := column_deriv k hħ v x μ
      rw [(d μ).unique ha]
      exact eq
    simp only [Finset.smul_sum, ← Matrix.mulVec_smul, de, freeHamiltonian, Matrix.add_mulVec,
      Matrix.sum_mulVec, Matrix.smul_mulVec]
    simp [k, Matrix.mulVec_smul, Matrix.mulVec_neg, Finset.sum_neg_distrib]
  constructor
  · intro h
    obtain ⟨D, d, eq⟩ := h 0
    simpa [Ψ, columnWave] using (point 0 D d).mp eq
  · intro h x
    choose D d _ using column_deriv k hħ v x
    refine ⟨D, d, (point x D d).mpr ?_⟩
    unfold Ψ columnWave
    rw [smul_comm E, h, Matrix.mulVec_smul]

/-- The spin-up rest spinor (1, 0, 0, 0). -/
def spinUp : Fin 4 → ℂ := ![1, 0, 0, 0]

/-- A nonzero test of the derived equation. At rest this polarization works exactly
at E = m, so E = 2m fails when m ≠ 0. -/
theorem standard_rest_iff (hm : m ≠ 0) (hħ : ħ ≠ 0) (E : ℝ) :
    DiracMatrix m ħ (columnWave (Fin.cons E (0 : Fin 3 → ℝ)) ħ spinUp) ↔ E = m := by
  have β : (standardCoeffs 0).mulVec spinUp = spinUp := by
    ext i
    fin_cases i <;> simp [standardCoeffs, spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have test := columnWave_iff standardCoeffs m E 0 hħ spinUp
  simp only [neg_zero, freeHamiltonian, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero, Matrix.smul_mulVec, β] at test
  rw [← standard_dirac_iff hm, test]
  constructor
  · intro h
    simpa [spinUp, Complex.real_smul] using congrFun h 0
  · rintro rfl; rfl

end Zitter
