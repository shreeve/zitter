/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CorrelationCircle

/-!
# Opposite four-momenta and the rotating null direction

Use the free Dirac density and current (1, α), with the charge stripped off.
The input is a coherent pair of opposite energy AND opposite momentum, with
the relative spinor convention fixed by α_y. This is a first-quantized wave,
not an assertion about preparation of a one-electron state.
-/

noncomputable section

namespace Zitter.CorrelationCircle

open CliffordAlgebra Real

/-- α_y flips energy at fixed x momentum. Applied to u(−φ), it produces the
negative-energy partner with spatial momentum opposite to that of u(φ). -/
theorem flip_energy (φ : ℝ) :
    (cos φ • B + sin φ • A 0).mulVec ((A 1).mulVec (rotated φ)) =
      -(A 1).mulVec (rotated φ) := by
  have hb : B * A 1 = -(A 1 * B) := standard_relations.anti _ _ (by decide)
  have ha : A 0 * A 1 = -(A 1 * A 0) := standard_relations.anti _ _ (by decide)
  have h : (cos φ • B + sin φ • A 0) * A 1 = -(A 1 * (cos φ • B + sin φ • A 0)) := by
    rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      hb, ha, smul_neg, smul_neg, neg_add]
  rw [Matrix.mulVec_mulVec, h, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, rotated_eigen]

/-- Real amplitudes a,d, relative phase θ. An overall phase is suppressed. -/
def pair (φ θ a d : ℝ) : Fin 4 → ℂ :=
  (a : ℂ) • rotated φ +
    ((d : ℂ) * (cos θ + Complex.I * sin θ)) • (A 1).mulVec (rotated (-φ))

/-- Free Dirac current in units of the charge. -/
def waveCurrent (ψ : Fin 4 → ℂ) : Spacetime :=
  ![(star ψ ⬝ᵥ ψ).re, (star ψ ⬝ᵥ (A 0).mulVec ψ).re,
    (star ψ ⬝ᵥ (A 1).mulVec ψ).re, (star ψ ⬝ᵥ (A 2).mulVec ψ).re]

private theorem two_slots (z w : ℂ) :
    waveCurrent ![z, 0, 0, w] = ![z.re^2 + z.im^2 + w.re^2 + w.im^2,
      -2 * (z.re * w.re + z.im * w.im), 2 * (z.im * w.re - z.re * w.im), 0] := by
  funext i
  fin_cases i <;> simp [waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

private theorem slots (φ θ a d : ℝ) :
    pair φ θ a d =
      ![↑a * ↑(cos (φ/2)) + (↑d * (↑(cos θ) + Complex.I * ↑(sin θ))) *
        (Complex.I * ↑(sin (φ/2))), 0, 0,
        -(↑a * ↑(sin (φ/2))) - (↑d * (↑(cos θ) + Complex.I * ↑(sin θ))) *
        (Complex.I * ↑(cos (φ/2)))] := by
  funext i
  fin_cases i <;> simp [pair, rotated_eq, A, standardCoeffs, neg_div] <;> ring_nf; simp

/-- The diagonal terms give a drift, the interference terms a rotating vector. -/
theorem pair_current (φ θ a d : ℝ) :
    waveCurrent (pair φ θ a d) =
      ![a^2 + d^2 - sin φ * (2*a*d*sin θ),
        sin φ * (a^2 + d^2) - 2*a*d*sin θ, cos φ * (2*a*d*cos θ), 0] := by
  have h := cos_sq_add_sin_sq (φ/2)
  have t := cos_sq_add_sin_sq θ
  have hc : cos φ = cos (φ/2) ^ 2 - sin (φ/2) ^ 2 := by
    rw [← cos_two_mul', mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hs : sin φ = 2 * sin (φ/2) * cos (φ/2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [slots, two_slots, hc, hs]
  generalize cos (φ/2) = c, sin (φ/2) = s, cos θ = u, sin θ = v at *
  funext i
  fin_cases i <;> simp [Complex.mul_re, Complex.mul_im]
  · linear_combination (a^2 + d^2) * h + d^2 * (c^2 + s^2) * t
  · linear_combination (-2*a*d*v) * h + 2*c*s*d^2 * t
  · ring

/-- The invariant norm detects the imbalance between the two modes. -/
theorem pair_norm (φ θ a d : ℝ) :
    Q (waveCurrent (pair φ θ a d)) = cos φ ^ 2 * (a^2 - d^2)^2 := by
  rw [pair_current, Q_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (4*a^2*d^2*sin θ^2 - (a^2 + d^2)^2) * sin_sq_add_cos_sq φ -
    4*a^2*d^2*cos φ^2 * sin_sq_add_cos_sq θ


private theorem angles (η : ℝ) :
    cos (arctan (sinh η)) = 1 / cosh η ∧ sin (arctan (sinh η)) = sinh η / cosh η := by
  have e : 1 + sinh η ^ 2 = cosh η ^ 2 := by linarith [cosh_sq_sub_sinh_sq η]
  rw [cos_arctan, sin_arctan, e, sqrt_sq (cosh_pos η).le]
  exact ⟨rfl, rfl⟩

/-- The current has zero Minkowski square precisely at equal weights. Includes
the zero wave. For example, the positive-energy mode alone has positive square. -/
theorem pair_null_iff (η θ a d : ℝ) :
    Q (waveCurrent (pair (arctan (sinh η)) θ a d)) = 0 ↔ a^2 = d^2 := by
  rw [pair_norm, (angles η).1, mul_eq_zero, or_iff_right (by have := cosh_pos η; positivity),
    sq_eq_zero_iff, sub_eq_zero]

private theorem boost_y (η y : ℝ) :
    lorentz (boost_mem_spin η) ![0, 0, y, 0] = ![0, 0, y, 0] := by
  apply vec_injective
  rw [vec_lorentz, vec_eq]
  simp only [boost, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_smul, add_zero, zero_add, map_add, map_smul, reverse.map_mul, reverse_γ, reverse.map_one]
  sta_norm
  match_scalars <;> first | ring1 | linear_combination y * cosh_sq_sub_sinh_sq (η / 2)

/-- Equal unit amplitudes give exactly the boosted zitter velocity, up to the
factor 2/cosh η from using two spinors each normalized to one in the lab. -/
theorem boosted_pair (η ω τ : ℝ) :
    waveCurrent (pair (arctan (sinh η)) (ω * τ) 1 1) =
      (2 / cosh η) • lorentz (boost_mem_spin η) (zitterVel ω τ) := by
  have split : zitterVel ω τ =
      ![1, -sin (ω * τ), 0, 0] + ![0, 0, cos (ω * τ), 0] := by
    funext i
    fin_cases i <;> simp [zitterVel]
  rw [pair_current, (angles η).1, (angles η).2, split, map_add, boost_lorentz_plane, boost_y]
  have := cosh_pos η
  funext i
  fin_cases i <;> simp [smul_eq_mul] <;> field_simp <;> ring

/-- The unit pair gives a genuine null direction at every phase, whereas
a pure positive-energy wave in this family never does. -/
theorem null_examples (η θ : ℝ) :
    waveCurrent (pair (arctan (sinh η)) θ 1 1) ≠ 0 ∧
    Q (waveCurrent (pair (arctan (sinh η)) θ 1 1)) = 0 ∧
    Q (waveCurrent (pair (arctan (sinh η)) θ 1 0)) ≠ 0 := by
  refine ⟨?_, (pair_null_iff ..).mpr rfl, mt (pair_null_iff ..).mp (by norm_num)⟩
  rw [← one_mul θ, boosted_pair]
  have := cosh_pos η
  intro h
  have h0 := (smul_eq_zero.mp h).resolve_left (by positivity)
  have he := congrArg vec h0
  rw [vec_lorentz, map_zero] at he
  have e := congrArg (fun x => reverse (boost η) * x * boost η) he
  simp only [mul_zero, zero_mul, ← mul_assoc] at e
  have inv := spin_reverse_mul (boost_mem_spin η)
  rw [inv, one_mul, mul_assoc, inv, mul_one] at e
  have eq := vec_injective (e.trans (map_zero vec).symm)
  simpa [zitterVel] using congrFun eq 0

/-- In units ħ = 1, follow x = (p/E)t. The opposite-momentum phase rate is
2m²/E. Flipping only energy gives 2E, strictly larger at nonzero p. -/
theorem phase_rates {m E p : ℝ} (hE : 0 < E) (hs : E ^ 2 = m ^ 2 + p ^ 2) :
    2 * (E - p * (p/E)) = 2*m^2/E ∧ (2*m^2/E = 2*E ↔ p = 0) ∧
    (p ≠ 0 → 2*m^2/E < 2*E) := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    nlinarith
  · rw [div_eq_iff hE.ne']
    constructor
    · intro h
      nlinarith
    · intro h
      subst p
      nlinarith
  · intro hp
    rw [div_lt_iff₀ hE]
    nlinarith [sq_pos_of_ne_zero hp]


/-- The two plane waves have four-momenta ±(m cosh η, m sinh η, 0, 0). -/
def pairedWave (m ħ η : ℝ) : Spacetime → Fin 4 → ℂ :=
  let φ := arctan (sinh η)
  let p : Fin 3 → ℝ := ![m * sinh η, 0, 0]
  let E := m * cosh η
  columnWave (Fin.cons E (-p)) ħ (rotated φ) +
    columnWave (Fin.cons (-E) (-(-p))) ħ ((A 1).mulVec (rotated (-φ)))

private theorem normalized_H (m η : ℝ) :
    freeHamiltonian standardCoeffs m ![m * sinh η, 0, 0] =
      (m * cosh η) • (cos (arctan (sinh η)) • B + sin (arctan (sinh η)) • A 0) := by
  rw [(angles η).1, (angles η).2, smul_add, smul_smul, smul_smul,
    show m * cosh η * (1 / cosh η) = m by have := cosh_pos η; field_simp,
    show m * cosh η * (sinh η / cosh η) = m * sinh η by have := cosh_pos η; field_simp]
  simp [freeHamiltonian, Fin.sum_univ_three, A, B]

private theorem add_solutions {m ħ : ℝ} {ψ χ : Spacetime → Fin 4 → ℂ}
    (h : HamiltonianEvolution standardCoeffs m ħ ψ)
    (k : HamiltonianEvolution standardCoeffs m ħ χ) :
    HamiltonianEvolution standardCoeffs m ħ (ψ + χ) := by
  intro x
  obtain ⟨D, hD, hd⟩ := h x
  obtain ⟨F, hF, hf⟩ := k x
  refine ⟨D + F, fun μ => (hD μ).add (hF μ), ?_⟩
  simp only [Pi.add_apply, smul_add, hd, hf, Matrix.mulVec_add, Finset.sum_add_distrib]
  abel

/-- Both frequency signs are needed in this construction. The sum satisfies the
project's free matrix PDE, including its directional derivative requirements. -/
theorem paired_solution {m ħ : ℝ} (hm : 0 < m) (hħ : ħ ≠ 0) (η : ℝ) :
    DiracMatrix m ħ (pairedWave m ħ η) := by
  apply (standard_dirac_iff hm.ne' _ _).mp
  apply add_solutions
  · rw [columnWave_iff _ _ _ _ hħ, normalized_H, Matrix.smul_mulVec, rotated_eigen]
  · rw [columnWave_iff _ _ _ _ hħ]
    have hp : -(![m * sinh η, 0, 0] : Fin 3 → ℝ) = ![m * sinh (-η), 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [hp, normalized_H, sinh_neg, arctan_neg, cosh_neg, Matrix.smul_mulVec,
      flip_energy, neg_smul, smul_neg]


private theorem phase_invariance (s : ℝ) (v : Fin 4 → ℂ) :
    waveCurrent (Complex.exp (↑s * Complex.I) • v) = waveCurrent v := by
  let z := Complex.exp (↑s * Complex.I)
  have hz : star z * z = 1 := by
    simp only [z, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_add_cancel, Complex.exp_zero]
  change waveCurrent (z • v) = _
  simp only [waveCurrent, StarModule.star_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_comm z (star z), hz, one_mul]

private theorem paired_phase (m ħ η : ℝ) (x : Spacetime) :
    pairedWave m ħ η x =
      let t := mdot (lorentz (boost_mem_spin η) (basis 0)) x
      Complex.exp (↑(-(m / ħ * t)) * Complex.I) •
        pair (arctan (sinh η)) (2*m/ħ*t) 1 1 := by
  dsimp only [pairedWave, pair, Pi.add_apply, columnWave]
  rw [boost_lorentz_basis0]
  have e (E : ℝ) (p : Fin 3 → ℝ) : (Fin.cons E p : Spacetime) = ![E, p 0, p 1, p 2] := by
    funext i
    fin_cases i <;> rfl
  simp only [Fin.sum_univ_four, e, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mdot, neg_neg, neg_zero,
    zero_mul, add_zero, sub_zero, Complex.ofReal_one, one_smul, one_mul, smul_add, smul_smul,
    mul_comm Complex.I (↑(sin _) : ℂ), ← Complex.exp_ofReal_mul_I, ← Complex.exp_add]
  congr 3 <;> push_cast <;> ring

/-- At every spacetime point the relative phase is evaluated at the comoving
time coordinate. No worldline assumption is needed for this current identity. -/
theorem paired_current_field (m ħ η : ℝ) (x : Spacetime) :
    waveCurrent (pairedWave m ħ η x) =
      (2 / cosh η) • lorentz (boost_mem_spin η)
        (zitterVel (2*m/ħ) (mdot (lorentz (boost_mem_spin η) (basis 0)) x)) := by
  rw [paired_phase]
  dsimp only
  rw [phase_invariance, boosted_pair]

/-- The actual boosted helix is tangent to the current of this exact solution.
τ is the proper time of the centre. The null curve has no proper-time clock. -/
theorem helix_tangent {m ħ : ℝ} (hm : 0 < m) (hħ : ħ ≠ 0) (η τ : ℝ) :
    let z := fun t => lorentz (boost_mem_spin η) (zitterPos (2*m/ħ) t)
    HasDerivAt z ((cosh η / 2) • waveCurrent (pairedWave m ħ η (z τ))) τ := by
  dsimp only
  rw [paired_current_field, mdot_lorentz, show mdot (basis 0) (zitterPos (2*m/ħ) τ) = τ by
    simp [mdot, basis, zitterPos], smul_smul,
    show cosh η / 2 * (2 / cosh η) = 1 by have := cosh_pos η; field_simp, one_smul]
  exact hasDerivAt_movingPos _ (div_ne_zero (by positivity) hħ) _


/-- Real Dirac bilinear Re ψ†(1,α)χ. The free canonical energy-momentum
column uses χ = iħ ∂_ν ψ. These are commuting complex wave amplitudes. -/
def flux (ψ χ : Fin 4 → ℂ) : Spacetime :=
  ![(star ψ ⬝ᵥ χ).re, (star ψ ⬝ᵥ (A 0).mulVec χ).re,
    (star ψ ⬝ᵥ (A 1).mulVec χ).re, (star ψ ⬝ᵥ (A 2).mulVec χ).re]

private theorem flux_symm (u v : Fin 4 → ℂ) : flux u v = flux v u := by
  funext i
  fin_cases i <;> simp [flux, A, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

/-- Opposite four-momenta cancel the interference in the real canonical
energy-momentum tensor, even when the ordinary current has interference. -/
theorem opposite_flux (u v : Fin 4 → ℂ) (k : ℝ) :
    flux (u + v) (k • u + (-k) • v) = k • (waveCurrent u - waveCurrent v) := by
  funext i
  have h := congrFun (flux_symm u v) i
  fin_cases i <;>
    simp only [flux, waveCurrent, star_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_smul, Complex.real_smul, Complex.mul_re,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h ⊢ <;>
    rw [h] <;> ring

private theorem column_current (k : Spacetime) (ħ : ℝ) (v : Fin 4 → ℂ) (x : Spacetime) :
    waveCurrent (columnWave k ħ v x) = waveCurrent v := by
  rw [columnWave, show -Complex.I / ↑ħ * ↑(∑ μ, k μ * x μ) =
      ↑(-(∑ μ, k μ * x μ) / ħ) * Complex.I by push_cast; ring, phase_invariance]

private theorem same_drift (φ : ℝ) :
    waveCurrent (rotated φ) = waveCurrent ((A 1).mulVec (rotated (-φ))) := by
  have h := pair_current φ 0 1 0
  have k := pair_current φ 0 0 1
  simp [pair] at h k
  exact h.trans k.symm

/-- All four columns vanish pointwise for the balanced pair. This is a
statement about the classical free canonical tensor, with no vacuum subtraction. -/
theorem paired_zero_tensor {ħ : ℝ} (hħ : ħ ≠ 0) (m η : ℝ) (x : Spacetime) (ν : Fin 4) :
    ∃ d, HasDerivAt (fun t : ℝ => pairedWave m ħ η (x + t • basis ν)) d 0 ∧
      flux (pairedWave m ħ η x) (Complex.I • ħ • d) = 0 := by
  let k : Spacetime := Fin.cons (m * cosh η) (-(![m * sinh η, 0, 0] : Fin 3 → ℝ))
  let φ := arctan (sinh η)
  have e : pairedWave m ħ η =
      columnWave k ħ (rotated φ) + columnWave (-k) ħ ((A 1).mulVec (rotated (-φ))) := by
    have neg : (Fin.cons (-(m * cosh η)) (-(-(![m * sinh η, 0, 0] : Fin 3 → ℝ))) :
        Spacetime) = -k := by
      funext i
      fin_cases i <;> rfl
    unfold pairedWave
    dsimp only
    rw [neg]
  obtain ⟨a, ha, ea⟩ := column_deriv k hħ (rotated φ) x ν
  obtain ⟨b, hb, eb⟩ := column_deriv (-k) hħ ((A 1).mulVec (rotated (-φ))) x ν
  rw [e]
  refine ⟨a + b, ha.add hb, ?_⟩
  rw [Pi.add_apply, smul_add, smul_add, ea, eb, Pi.neg_apply, opposite_flux,
    column_current, column_current, same_drift, sub_self, smul_zero]

/-- A positive rest wave has a nonzero energy density with the same convention. -/
theorem rest_energy_density {m ħ : ℝ} (hm : 0 < m) (hħ : ħ ≠ 0) (x : Spacetime) :
    let ψ := columnWave (Fin.cons m (0 : Fin 3 → ℝ)) ħ spinUp
    DiracMatrix m ħ ψ ∧ ∃ d, HasDerivAt (fun t : ℝ => ψ (x + t • basis 0)) d 0 ∧
      flux (ψ x) (Complex.I • ħ • d) 0 = m := by
  obtain ⟨d, hd, eq⟩ := column_deriv (Fin.cons m (0 : Fin 3 → ℝ)) hħ spinUp x 0
  refine ⟨(standard_rest_iff hm.ne' hħ m).mpr rfl, d, hd, ?_⟩
  rw [eq, Fin.cons_zero]
  have h := congrFun (column_current (Fin.cons m (0 : Fin 3 → ℝ)) ħ spinUp x) 0
  simp only [waveCurrent, Matrix.cons_val_zero] at h
  simp only [flux, Matrix.cons_val_zero, dotProduct_smul, Complex.real_smul,
    Complex.mul_re, h, Complex.ofReal_re, Complex.ofReal_im]
  simp [spinUp, dotProduct, Fin.sum_univ_four]


/-- Two positive energies, 4 and 5, at mass 4. Their momenta are zero and
(3,0,0). At the origin the current is null but the energy density is 12.
This tests the opposite-four-momentum restriction in the tensor result. -/
theorem positive_interference :
    let k : Spacetime := Fin.cons 4 (-(0 : Fin 3 → ℝ))
    let l : Spacetime := Fin.cons 5 (-(![3, 0, 0] : Fin 3 → ℝ))
    let u := columnWave k 1 ![-2, 0, 0, 0]
    let v := columnWave l 1 ![3, 0, 0, -1]
    let ψ := u + v
    DiracMatrix 4 1 u ∧ DiracMatrix 4 1 v ∧ DiracMatrix 4 1 ψ ∧
      waveCurrent (ψ 0) = ![2, 2, 0, 0] ∧ Q (waveCurrent (ψ 0)) = 0 ∧
      ∃ d, HasDerivAt (fun t : ℝ => ψ (0 + t • basis 0)) d 0 ∧
        flux (ψ 0) (Complex.I • (1 : ℝ) • d) 0 = 12 := by
  intro k l u v ψ
  have hu : HamiltonianEvolution standardCoeffs 4 1 u := by
    unfold u k
    rw [columnWave_iff _ _ _ _ one_ne_zero]
    funext i
    fin_cases i <;> norm_num [freeHamiltonian, standardCoeffs, Complex.real_smul]
  have hv : HamiltonianEvolution standardCoeffs 4 1 v := by
    unfold v l
    rw [columnWave_iff _ _ _ _ one_ne_zero]
    funext i
    fin_cases i <;> norm_num [freeHamiltonian, Fin.sum_univ_three, standardCoeffs,
      Complex.real_smul]
  have hj : waveCurrent (ψ 0) = ![2, 2, 0, 0] := by
    funext i
    fin_cases i <;> norm_num [ψ, u, v, columnWave, waveCurrent, A, standardCoeffs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
  have std := standard_dirac_iff (by norm_num : (4 : ℝ) ≠ 0) 1
  refine ⟨(std _).mp hu, (std _).mp hv, (std _).mp (add_solutions hu hv), hj, ?_, ?_⟩
  · rw [hj, Q_apply]
    norm_num
  · obtain ⟨a, ha, ea⟩ := column_deriv k one_ne_zero ![-2, 0, 0, 0] 0 0
    obtain ⟨b, hb, eb⟩ := column_deriv l one_ne_zero ![3, 0, 0, -1] 0 0
    refine ⟨a + b, ha.add hb, ?_⟩
    rw [smul_add, smul_add, ea, eb]
    norm_num [flux, ψ, u, v, k, l, columnWave, dotProduct, Fin.sum_univ_four, Complex.real_smul]

end Zitter.CorrelationCircle
