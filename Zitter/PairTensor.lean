/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoostedPair

/-!
# A pointwise constraint for any two free modes at opposite four-momenta

Here k is a covector. No axis, spin orientation, relative phase, or amplitude
ratio is prescribed. Use the real free canonical energy-momentum tensor
T^μ_ν = Re ψ† α^μ iħ ∂_ν ψ for commuting complex waves, with α⁰ = 1.
-/

noncomputable section
namespace Zitter.CorrelationCircle

private abbrev Column := Fin 4 → ℂ

/-- Scalar Dirac bilinear, in the same representation as waveCurrent. -/
def scalarDensity (ψ : Fin 4 → ℂ) : ℝ := (star ψ ⬝ᵥ B.mulVec ψ).re

set_option maxHeartbeats 1200000 in
-- Expand a quartic identity in eight real spinor components.
/-- Matrix Fierz identity. In particular a null vector current forces zero
scalar density. No field equation is used in this step. -/
theorem current_square (ψ : Fin 4 → ℂ) :
    Q (waveCurrent ψ) = scalarDensity ψ ^ 2 +
      (2 * (star (ψ 0) * ψ 2 + star (ψ 1) * ψ 3).im)^2 := by
  simp [Q_apply, waveCurrent, scalarDensity, B, A, standardCoeffs, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
  ring

private def slash (k : Spacetime) (ψ : Column) : Column :=
  ∑ μ, (γhatUp μ).mulVec (k μ • ψ)

set_option maxHeartbeats 1400000 in
-- Multiply out the four gamma matrices in each of the four flux components.
private theorem contracted (k : Spacetime) (ψ : Column) :
    flux ψ (slash k ψ) = scalarDensity ψ • (fun μ => η μ * k μ) := by
  funext i
  fin_cases i <;>
    simp [flux, scalarDensity, slash, B, A, standardCoeffs, γhatUp, γhat, η, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

private theorem on_mode {m ħ : ℝ} (hħ : ħ ≠ 0) {k : Spacetime} {u : Column}
    (hu : DiracMatrix m ħ (columnWave k ħ u)) (x : Spacetime) :
    slash k (columnWave k ħ u x) = m • columnWave k ħ u x := by
  obtain ⟨D, hd, eq⟩ := hu x
  have e (μ : Fin 4) : Complex.I • ħ • D μ = k μ • columnWave k ħ u x := by
    obtain ⟨d, h, a⟩ := column_deriv k hħ u x μ
    rw [(hd μ).unique h]
    exact a
  simpa only [Finset.smul_sum, ← Matrix.mulVec_smul, e, slash] using eq

private theorem flux_scale (r : ℝ) (u v : Column) :
    flux u (r • v) = r • flux u v := by
  funext i
  fin_cases i <;> simp [flux, Matrix.mulVec_smul, dotProduct_smul, Complex.real_smul,
    Complex.mul_re]

/-- Exact canonical tensor of any pair at k and −k. Both waves must solve the
same free Dirac equation. Each column is fixed by the scalar density of the sum. -/
theorem tensor_factor {m ħ : ℝ} (hħ : ħ ≠ 0) {k : Spacetime} {u v : Fin 4 → ℂ}
    (hu : DiracMatrix m ħ (columnWave k ħ u))
    (hv : DiracMatrix m ħ (columnWave (-k) ħ v)) (x : Spacetime) (ν : Fin 4) :
    let ψ := columnWave k ħ u + columnWave (-k) ħ v
    ∃ d, HasDerivAt (fun t : ℝ => ψ (x + t • basis ν)) d 0 ∧
      m • flux (ψ x) (Complex.I • ħ • d) =
        (k ν * scalarDensity (ψ x)) • (fun μ => η μ * k μ) := by
  dsimp only [Pi.add_apply]
  obtain ⟨a, ha, ea⟩ := column_deriv k hħ u x ν
  obtain ⟨b, hb, eb⟩ := column_deriv (-k) hħ v x ν
  have h := on_mode hħ hv x
  have diff : slash k (columnWave k ħ u x + columnWave (-k) ħ v x) =
      m • (columnWave k ħ u x - columnWave (-k) ħ v x) := by
    have neg : slash k (columnWave (-k) ħ v x) = -(m • columnWave (-k) ħ v x) := by
      rw [← h]
      simp [slash, Matrix.mulVec_neg, Finset.sum_neg_distrib]
    rw [show ∀ a b, slash k (a + b) = slash k a + slash k b from by
      intros; simp only [slash, smul_add, Matrix.mulVec_add, Finset.sum_add_distrib],
      on_mode hħ hu, neg, smul_sub, sub_eq_add_neg]
  refine ⟨a + b, ha.add hb, ?_⟩
  rw [smul_add, smul_add, ea, eb, Pi.neg_apply, neg_smul, ← sub_eq_add_neg, ← smul_sub,
    ← flux_scale, smul_comm m, ← diff, flux_scale, contracted, smul_smul]

/-- A null current at even one event forces the entire real canonical tensor
there to vanish. The restriction to opposite four-momenta is essential here. -/
theorem null_forces_zero_tensor {m ħ : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0)
    {k : Spacetime} {u v : Fin 4 → ℂ} (hu : DiracMatrix m ħ (columnWave k ħ u))
    (hv : DiracMatrix m ħ (columnWave (-k) ħ v)) (x : Spacetime)
    (hn : Q (waveCurrent (columnWave k ħ u x + columnWave (-k) ħ v x)) = 0) (ν : Fin 4) :
    let ψ := columnWave k ħ u + columnWave (-k) ħ v
    ∃ d, HasDerivAt (fun t : ℝ => ψ (x + t • basis ν)) d 0 ∧
      flux (ψ x) (Complex.I • ħ • d) = 0 := by
  rw [current_square] at hn
  have hz := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hn
  have hs := sq_eq_zero_iff.mp hz.1
  obtain ⟨d, hd, e⟩ := tensor_factor hħ hu hv x ν
  rw [Pi.add_apply, hs, mul_zero, zero_smul] at e
  exact ⟨d, hd, (smul_eq_zero.mp e).resolve_left hm⟩

private theorem positive_scalar {m ħ : ℝ} (hm : 0 < m) (hħ : ħ ≠ 0)
    {k : Spacetime} {u : Column} (hk : 0 < k 0) (hu : DiracMatrix m ħ (columnWave k ħ u))
    (hn : 0 < waveCurrent u 0) : 0 < scalarDensity u := by
  have h := contracted k (columnWave k ħ u 0)
  rw [on_mode hħ hu, flux_scale] at h
  have e : m * waveCurrent u 0 = scalarDensity u * k 0 := by
    simpa [columnWave, flux, waveCurrent, η] using congrFun h 0
  exact pos_of_mul_pos_left (e ▸ mul_pos hm hn) hk.le

private theorem real_scalar (v : Column) : star v ⬝ᵥ B.mulVec v = ↑(scalarDensity v) := by
  apply Complex.ext
  · rfl
  · simp [B, standardCoeffs, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.mul_im]
    ring

private theorem null_root (u v : Column) {z : ℂ} (hz : star z * z = 1)
    (h : Q (waveCurrent (u + z • v)) = 0) :
    (star u ⬝ᵥ B.mulVec v) * z^2 + ↑(scalarDensity u + scalarDensity v) * z +
      (star v ⬝ᵥ B.mulVec u) = 0 := by
  rw [current_square] at h
  have hs := sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h).1
  have eq := real_scalar (u + z • v)
  rw [hs, Complex.ofReal_zero, star_add, StarModule.star_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, real_scalar u, real_scalar v] at eq
  simp only [smul_eq_mul] at eq
  rw [Complex.ofReal_add]
  linear_combination z * eq - (star v ⬝ᵥ B.mulVec u + z * ↑(scalarDensity v)) * hz

private theorem roots {a b c x y z : ℂ} (hb : b ≠ 0)
    (hx : a * x ^ 2 + b * x + c = 0) (hy : a * y ^ 2 + b * y + c = 0)
    (hz : a * z ^ 2 + b * z + c = 0) :
    x = y ∨ x = z ∨ y = z := by
  by_contra! hn
  have hxy : a * (x + y) + b = 0 := by
    apply (mul_eq_zero.mp (show (x-y) * (a * (x+y) + b) = 0 by
      linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr hn.1)
  have hxz : a * (x + z) + b = 0 := by
    apply (mul_eq_zero.mp (show (x-z) * (a * (x+z) + b) = 0 by
      linear_combination hx - hz)).resolve_left (sub_ne_zero.mpr hn.2.1)
  have ha := (mul_eq_zero.mp (show a * (y-z) = 0 by
    linear_combination hxy - hxz)).resolve_right (sub_ne_zero.mpr hn.2.2)
  exact hb (by simpa [ha] using hxy)

/-- Two nonzero positive-energy modes of the same positive mass allow at most two
distinct unit relative phases with null current. Normalizations are arbitrary.
The time components of the individual currents are required to be positive. -/
theorem positive_null_phases {m ħ : ℝ} (hm : 0 < m) (hħ : ħ ≠ 0)
    {k l : Spacetime} {u v : Fin 4 → ℂ} (hk : 0 < k 0) (hl : 0 < l 0)
    (hu : DiracMatrix m ħ (columnWave k ħ u)) (hv : DiracMatrix m ħ (columnWave l ħ v))
    (nu : 0 < waveCurrent u 0) (nv : 0 < waveCurrent v 0)
    {x y z : ℂ} (hx : star x * x = 1) (hy : star y * y = 1) (hz : star z * z = 1)
    (qx : Q (waveCurrent (u + x • v)) = 0) (qy : Q (waveCurrent (u + y • v)) = 0)
    (qz : Q (waveCurrent (u + z • v)) = 0) : x = y ∨ x = z ∨ y = z := by
  have pos := add_pos (positive_scalar hm hħ hk hu nu) (positive_scalar hm hħ hl hv nv)
  exact roots (Complex.ofReal_ne_zero.mpr pos.ne') (null_root u v hx qx)
    (null_root u v hy qy) (null_root u v hz qz)

end Zitter.CorrelationCircle
