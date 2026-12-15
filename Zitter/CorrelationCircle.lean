/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Darwin

/-!
# The free Dirac rest frame as a two-time correlation

Work at momentum zero in the original Dirac representation, c = 1. H = mβ,
vᵢ = αᵢ and dO/dt = (i/ħ)[H,O] are the Hamiltonian, velocity and Heisenberg
evolution inputs. Set θ = 2mt/ħ and r = ħ/(2m). V is the evolved velocity and
r D is its zero-mean oscillatory primitive. These are operators on the full
four-dimensional space. We take expectations in the positive-energy subspace.
-/

noncomputable section

namespace Zitter.CorrelationCircle

open Real
open scoped Matrix.Norms.Elementwise

abbrev M := SpinMatrix 4
abbrev B : M := standardCoeffs 0
abbrev A (i : Fin 3) : M := standardCoeffs i.succ

/-- Oscillatory displacement at phase zero, measured in units r. -/
def K (i : Fin 3) : M := (-Complex.I) • (B * A i)

def V (i : Fin 3) (θ : ℝ) : M := cos θ • A i - sin θ • K i
def D (i : Fin 3) (θ : ℝ) : M := cos θ • K i + sin θ • A i

private theorem swap (i : Fin 3) : A i * B = -(B * A i) :=
  standard_relations.anti _ _ (Fin.succ_ne_zero i)

private theorem bb : B * B = 1 := standard_relations.square 0

theorem kk (i j : Fin 3) : K i * K j = A i * A j := by
  unfold K
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I,
    neg_one_smul, ← mul_assoc, mul_assoc B (A i), swap, mul_neg, ← mul_assoc, bb,
    one_mul, neg_mul, neg_neg]

theorem ak (i j : Fin 3) : A i * K j = -(K i * A j) := by
  unfold K
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, swap, neg_mul, smul_neg]

/-- The matrix family V satisfies the free Heisenberg equation in phase θ. -/
theorem heisenberg (i : Fin 3) (θ : ℝ) :
    HasDerivAt (V i) ((Complex.I / 2) • (B * V i θ - V i θ * B)) θ := by
  have bk : B * K i = (-Complex.I) • A i := by
    rw [K, mul_smul_comm, ← mul_assoc, bb, one_mul]
  have kb : K i * B = Complex.I • A i := by
    rw [K, smul_mul_assoc, mul_assoc, swap, mul_neg, ← mul_assoc, bb, one_mul,
      smul_neg, neg_smul, neg_neg]
  have h := ((hasDerivAt_cos θ).smul_const (A i)).sub ((hasDerivAt_sin θ).smul_const (K i))
  convert h using 1 <;> try rfl
  simp only [V, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, bk, kb, swap]
  unfold K
  simp only [← Complex.coe_smul, Complex.ofReal_neg]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

/-- At physical frequency ω, the oscillating displacement has derivative V. -/
theorem displacement_deriv {ω : ℝ} (hω : ω ≠ 0) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => ω⁻¹ • D i (ω * s)) (V i (ω * t)) t := by
  have l := (hasDerivAt_id' t).const_mul ω
  have h := ((l.cos.smul_const (K i)).add (l.sin.smul_const (A i))).const_smul ω⁻¹
  convert h using 1 <;> try rfl
  apply smul_right_injective M hω
  simp only [smul_inv_smul₀ hω]
  unfold V
  module

/-- Products of dimensionless displacement and velocity at two phases agree. -/
theorem same_correlation (i j : Fin 3) (θ : ℝ) :
    D i θ * D j 0 = V i θ * V j 0 := by
  simp only [D, V, cos_zero, sin_zero, one_smul, zero_smul, add_zero, sub_zero,
    add_mul, sub_mul, smul_mul_assoc, kk, ak, smul_neg]
  rw [sub_eq_add_neg]

/-- All three displacement variances equal r², and distinct directions anticommute. -/
theorem displacement_square (r : ℝ) (i : Fin 3) :
    (r • K i) * (r • K i) = r ^ 2 • (1 : M) := by
  rw [smul_mul_assoc, mul_smul_comm, kk, show A i * A i = 1 from standard_relations.square _,
    smul_smul, pow_two]

theorem displacement_anti (i j : Fin 3) (h : i ≠ j) :
    K i * K j = -(K j * K i) := by
  rw [kk, kk]
  exact standard_relations.anti _ _ (mt Fin.succ_inj.mp h)

/-! ## Spin dependence

For −1 ≤ s ≤ 1 the diagonal positive-energy rest density matrix has weights
(1+s)/2 and (1−s)/2 in the spin-up and spin-down slots. Its transverse correlations
are independent of the choice of spinor phase. -/

/-- Real part of the expectation in a spin mixture. -/
def avg (s : ℝ) (O : M) : ℝ := (1+s)/2 * (O 0 0).re + (1-s)/2 * (O 1 1).re

private theorem avg_sub (s : ℝ) (L N : M) : avg s (L - N) = avg s L - avg s N := by
  simp only [avg, Matrix.sub_apply, Complex.sub_re]
  ring

private theorem avg_smul (s r : ℝ) (O : M) : avg s (r • O) = r * avg s O := by
  simp only [avg, Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private theorem avg_one (s : ℝ) : avg s 1 = 1 := by
  simp only [avg, Matrix.one_apply_eq, Complex.one_re]
  ring

/-- The rest state has zero mean velocity at every phase in every direction. -/
theorem zero_mean (s θ : ℝ) (i : Fin 3) : avg s (V i θ) = 0 := by
  rw [V, avg_sub, avg_smul, avg_smul]
  fin_cases i <;>
    simp [avg, K, A, B, standardCoeffs]

/-- The two-time correlation with initial direction j, read out along i.
Taking the real part gives the symmetrized correlation for these Hermitian velocities. -/
def corr (s θ : ℝ) (i j : Fin 3) : ℝ := avg s (V i θ * V j 0)

private theorem expand_corr (s θ : ℝ) (i j : Fin 3) :
    corr s θ i j = cos θ * avg s (A i * A j) - sin θ * avg s (K i * A j) := by
  simp only [corr, V, cos_zero, sin_zero, one_smul, zero_smul, sub_zero, sub_mul,
    smul_mul_assoc, avg_sub, avg_smul]

/-- All three diagonal correlations start at one. Thus a single classical
velocity of length at most one cannot have the same three second moments. -/
theorem diagonal (s θ : ℝ) (i : Fin 3) : corr s θ i i = cos θ := by
  rw [expand_corr, show A i * A i = 1 from standard_relations.square _, avg_one, K,
    smul_mul_assoc, mul_assoc, show A i * A i = 1 from standard_relations.square _, mul_one]
  simp [avg, B, standardCoeffs]

private theorem transverse (s : ℝ) :
    avg s (A 1 * A 0) = 0 ∧ avg s (K 1 * A 0) = -s ∧ avg s (K 0 * A 1) = s := by
  simp [avg, K, A, B, standardCoeffs, Matrix.mul_apply, Fin.sum_univ_four]
  constructor <;> ring

theorem yx (s θ : ℝ) : corr s θ 1 0 = s * sin θ := by
  rw [expand_corr, (transverse s).1, (transverse s).2.1]
  ring

theorem xy (s θ : ℝ) : corr s θ 0 1 = -s * sin θ := by
  have a : A 0 * A 1 = -(A 1 * A 0) := standard_relations.anti _ _ (by decide)
  have b : avg s (A 0 * A 1) = 0 := by
    rw [a]
    simp [avg, A, standardCoeffs]
  rw [expand_corr, b, (transverse s).2.2]
  ring

/-- Both unit polarizations give circles of opposite orientation. The unpolarized
mixture collapses to a line in this pair of components. -/
theorem polarization (s θ : ℝ) :
    corr s θ 0 0 ^ 2 + corr s θ 1 0 ^ 2 = 1 - (1 - s ^ 2) * sin θ ^ 2 := by
  rw [diagonal, yx]
  linear_combination sin_sq_add_cos_sq θ

/-- For spin up, the x and y columns of the transverse correlation matrix
are precisely the two rotating frame axes of the project's rest plane wave. -/
theorem rest_axes (ω t : ℝ) :
    corr 1 (ω * t) 0 0 • γ 1 + corr 1 (ω * t) 1 0 • γ 2 = frame ω t 1 ∧
    corr 1 (ω * t) 0 1 • γ 1 + corr 1 (ω * t) 1 1 • γ 2 = frame ω t 2 := by
  simp only [diagonal, yx, xy, frame, rotor_γ1, rotor_γ2, one_mul, neg_one_mul, neg_smul]
  simp [sub_eq_add_neg, add_comm]

/-- Compare the mixed displacement-velocity moment and the diagonal quadratic
coefficient with the standard magnetic moment and Darwin term. These are
operator identities. No external-field interaction is derived here. -/
theorem moments {m : ℝ} (hm : 0 < m) (q : ℝ) :
    let r : ℝ := 1 / (2 * m)
    q / 2 * avg 1 ((r • K 0) * A 1 - (r • K 1) * A 0) = q / (2 * m) ∧
    ∀ i, avg 1 ((r • K i) * (r • K i)) / 2 = diracDarwin 1 m := by
  dsimp only
  constructor
  · rw [smul_mul_assoc, smul_mul_assoc, avg_sub, avg_smul, avg_smul,
      (transverse 1).2.2, (transverse 1).2.1]
    ring
  · intro i
    rw [displacement_square, avg_smul, avg_one]
    unfold diracDarwin
    field_simp
    ring

/-- The same matrix Kₓ that sets the oscillatory displacement generates the
rest-to-moving spinor rotation at angle φ = arctan(Q/(2m)). -/
def rotated (φ : ℝ) : Fin 4 → ℂ :=
  (cos (φ/2) : ℂ) • spinUp - (Complex.I * sin (φ/2)) • (K 0).mulVec spinUp

theorem rotated_eq (φ : ℝ) :
    rotated φ = ![↑(cos (φ/2)), 0, 0, -↑(sin (φ/2))] := by
  funext i
  have key (z : ℂ) : Complex.I * (z * Complex.I) = -z := by
    rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]
  fin_cases i <;> simp [rotated, K, A, B, standardCoeffs, spinUp, mul_assoc, key]

/-- The spinor produced by K is a unit vector and gives the two normalized
Breit-frame transition amplitudes directly from the matrices. -/
theorem spinor_circle (φ : ℝ) :
    star (rotated φ) ⬝ᵥ rotated φ = 1 ∧
    star (rotated φ) ⬝ᵥ rotated (-φ) = ↑(corr 1 φ 0 0) ∧
    star (rotated φ) ⬝ᵥ (A 1).mulVec (rotated (-φ)) = Complex.I * ↑(corr 1 φ 1 0) := by
  have h₁ := cos_sq_add_sin_sq (φ/2)
  have h₂ : cos φ = cos (φ/2) ^ 2 - sin (φ/2) ^ 2 := by
    rw [← cos_two_mul', mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h₃ : sin φ = 2 * sin (φ/2) * cos (φ/2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [diagonal, yx, one_mul, rotated_eq, neg_div, cos_neg, sin_neg, Complex.ofReal_neg,
    neg_neg]
  generalize cos (φ/2) = c, sin (φ/2) = d at *
  constructor
  · have sq : (c : ℂ) * c + (d : ℂ) * d = 1 := by
      exact_mod_cast (by nlinarith : c * c + d * d = 1)
    simpa [dotProduct, Fin.sum_univ_four] using sq
  constructor
  · rw [h₂]
    simp [dotProduct, Fin.sum_univ_four]
    ring
  · rw [h₃]
    simp [A, standardCoeffs, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- Kinematic angle, not an identification of momentum with elapsed time. -/
theorem angle (x : ℝ) :
    corr 1 (arctan x) 0 0 = 1 / √(1 + x ^ 2) ∧
    corr 1 (arctan x) 1 0 = x / √(1 + x ^ 2) := by
  rw [diagonal, yx, cos_arctan, sin_arctan, one_mul]
  exact ⟨rfl, rfl⟩

/-- Positive energy eigenstate at m/E = cos φ and p/E = sin φ. -/
theorem rotated_eigen (φ : ℝ) :
    (cos φ • B + sin φ • A 0).mulVec (rotated φ) = rotated φ := by
  have h₁ := cos_sq_add_sin_sq (φ/2)
  have h₂ : cos φ = cos (φ/2) ^ 2 - sin (φ/2) ^ 2 := by
    rw [← cos_two_mul', mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h₃ : sin φ = 2 * sin (φ/2) * cos (φ/2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [rotated_eq, h₂, h₃]
  generalize cos (φ/2) = c, sin (φ/2) = d at *
  have sq : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast h₁
  funext i
  fin_cases i <;> simp [A, B, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Complex.real_smul]
  · linear_combination (c : ℂ) * sq
  · linear_combination -(d : ℂ) * sq

/-- A scalar energy shift drops out of the Heisenberg commutator, including
a spatially uniform scalar potential evaluated at the given time. -/
theorem energy_shift (H O : M) (a : ℝ) :
    (H + a • (1 : M)) * O - O * (H + a • (1 : M)) = H * O - O * H := by
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

/-- The displacement products used for the moment calculation are independent
of the chosen time origin. -/
theorem at_any_phase (θ : ℝ) (i j : Fin 3) :
    D i θ * D j θ = K i * K j ∧ D i θ * V j θ = K i * A j := by
  constructor <;>
    simp only [D, V, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, kk, ak, smul_neg]
  · linear_combination (norm := module) (sin_sq_add_cos_sq θ) • (A i * A j)
  · linear_combination (norm := module) (sin_sq_add_cos_sq θ) • (K i * A j)

/-- The positive-energy rest projection removes each velocity separately.
It does not remove the product of two velocities. -/
def P : M := (1/2 : ℝ) • (1 + B)

theorem project_pos : P * P = P := by
  simp only [P, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, bb]
  module

private theorem off_diagonal {O : M} (h : O * B = -(B * O)) : P * O * P = 0 := by
  have e : (1 + B) * O * (1 + B) = 0 := by
    rw [mul_add, mul_one, mul_assoc, h, mul_neg, ← mul_assoc, add_mul (1 : M) B B,
      one_mul, bb, add_comm B, add_neg_cancel]
  rw [P, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, e, smul_zero, smul_zero]

theorem projection (i : Fin 3) (θ : ℝ) :
    P * V i θ * P = 0 ∧ P * (V i 0 * V i 0) * P = P := by
  have k : K i * B = -(B * K i) := by
    rw [K, smul_mul_assoc, mul_smul_comm, mul_assoc, swap, mul_neg, smul_neg]
  constructor
  · apply off_diagonal
    simp only [V, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, swap, k, smul_neg]
    abel
  · simp only [V, cos_zero, sin_zero, one_smul, zero_smul, sub_zero,
      show A i * A i = 1 from standard_relations.square _, mul_one, project_pos]

/-- Unit spin-up, at time t. Rescale by the inverse frequency and the correlation
is exactly the radial vector used in the zitter model, in the stated free frame. -/
theorem radial_correlation (ω t : ℝ) :
    ω⁻¹ • (corr 1 (ω * t) 0 0 • γ 1 + corr 1 (ω * t) 1 0 • γ 2) = vec (radial ω t) := by
  rw [(rest_axes ω t).1, vec_radial]

open Filter Topology

/-- Classical velocity samples obey a bound on the sum of their squared components.
The total of these three equal-time quantum correlations is three, even for zero spin
polarization. The speed limit for any classical velocity sample in these units is one. -/
theorem no_classical_velocity (s : ℝ) {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    x ^ 2 + y ^ 2 + z ^ 2 < ∑ i, corr s 0 i i := by
  simp only [diagonal, cos_zero, Fin.sum_univ_three]
  linarith

/-- Compare with the coefficient from the actual normalized spinor overlap. This
is the small-transfer curvature in this frame and normalization, not a Sachs radius.
The input for comparison is the project's Foldy-Wouthuysen coefficient. -/
theorem electric_limit {m : ℝ} (hm : 0 < m) :
    Tendsto (fun Q : ℝ => (1 - corr 1 (arctan (Q / (2 * m))) 0 0) / Q ^ 2)
      (𝓝[≠] 0) (𝓝 (diracDarwin 1 m)) := by
  let d (Q : ℝ) := √(1 + (Q / (2 * m)) ^ 2)
  let f (Q : ℝ) := 1 / (4 * m ^ 2 * d Q * (d Q + 1))
  have dp (Q : ℝ) : 0 < d Q := by unfold d; positivity
  have fc : ContinuousAt f 0 := by
    unfold f d
    fun_prop (disch := positivity)
  have f0 : f 0 = diracDarwin 1 m := by
    simp only [f, d, diracDarwin, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sqrt_one, mul_one]
    ring
  rw [← f0]
  apply (fc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with Q hQ
  have hn : Q ≠ 0 := hQ
  rw [(angle _).1]
  change 1 / (4 * m ^ 2 * d Q * (d Q + 1)) = (1 - 1 / d Q) / Q ^ 2
  have sq : d Q ^ 2 = 1 + (Q / (2 * m)) ^ 2 := Real.sq_sqrt (by positivity)
  have hd := dp Q
  field_simp at sq ⊢
  nlinarith

end Zitter.CorrelationCircle
