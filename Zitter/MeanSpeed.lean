/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PairTensor

/-!
# The local light-speed ring and the bulk speed of a packet

P is the position probability law, M the momentum probability law. Normalize
the position spinor pointwise away from nodes. For positive energies the
Plancherel identity for the scalar density is an explicit hypothesis below.
-/

noncomputable section
namespace Zitter.PositiveRing
open CorrelationCircle MeasureTheory

/-- Sum of squared spatial components of the current. It is squared speed
only on columns normalized to unit time component of the current. -/
def spatialSq (v : Fin 4 → ℂ) : ℝ :=
  let j := waveCurrent v
  j 1 ^ 2 + j 2 ^ 2 + j 3 ^ 2

private theorem local_bound (v : Fin 4 → ℂ) (hv : waveCurrent v 0 = 1) :
    spatialSq v + scalarDensity v ^ 2 ≤ 1 := by
  have h := current_square v
  rw [Q_apply, hv] at h
  unfold spatialSq
  dsimp only
  nlinarith [sq_nonneg (2 * (star (v 0) * v 2 + star (v 1) * v 3).im)]

/-- Jensen's inequality for inverse energy, by comparison with the tangent
line at the mean. -/
private theorem inverse_bound {Y : Type*} [MeasurableSpace Y]
    (M : Measure Y) [IsProbabilityMeasure M] (e : Y → ℝ) {m B : ℝ}
    (hm : 0 < m) (hB : 0 < B) (he : ∀ᵐ p ∂M, 0 < e p)
    (hi : Integrable e M) (hj : Integrable (fun p => m / e p) M)
    (hb : ∫ p, e p ∂M = B) : m / B ≤ ∫ p, m / e p ∂M := by
  have h := integral_mono_ae (integrable_const (2*m*B))
      ((hi.const_mul m).add (hj.const_mul (B^2))) (by
    filter_upwards [he] with p hp
    change 2*m*B ≤ m * e p + B^2 * (m / e p)
    field_simp
    nlinarith [mul_nonneg hm.le (sq_nonneg (B - e p))])
  simp only [Pi.add_apply] at h
  rw [integral_const, integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul,
    integral_const_mul, hb, probReal_univ, one_smul] at h
  apply (mul_le_mul_iff_right₀ (pow_pos hB 2)).mp
  rw [show B^2 * (m/B) = m*B by field_simp]
  linarith

/-- For a positive-energy packet the probability-weighted mean squared speed
is strictly below one. The Fourier input is the scalar-density identity hFourier.
B denotes finite mean energy. Both probability laws and integrability are explicit. -/
theorem mean_speed_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (M : Measure Y) [IsProbabilityMeasure M]
    (v : X → Fin 4 → ℂ) (e : Y → ℝ) {m B : ℝ} (hm : 0 < m) (hB : 0 < B)
    (hv : ∀ᵐ x ∂P, waveCurrent (v x) 0 = 1) (he : ∀ᵐ p ∂M, 0 < e p)
    (hi : Integrable e M) (hj : Integrable (fun p => m / e p) M)
    (hs : Integrable (fun x => scalarDensity (v x)) P)
    (hw : Integrable (fun x => spatialSq (v x)) P)
    (hb : ∫ p, e p ∂M = B)
    (hFourier : (∫ x, scalarDensity (v x) ∂P) = ∫ p, m / e p ∂M) :
    (∫ x, spatialSq (v x) ∂P) ≤ 1 - (m/B)^2 ∧ 1 - (m/B)^2 < 1 := by
  have lower := inverse_bound M e hm hB he hi hj hb
  have h := integral_mono_ae (hw.add (hs.const_mul (2*(m/B))))
      (integrable_const (1 + (m/B)^2)) (by
    filter_upwards [hv] with x hx
    change spatialSq (v x) + 2*(m/B)*scalarDensity (v x) ≤ 1 + (m/B)^2
    nlinarith [local_bound (v x) hx, sq_nonneg (scalarDensity (v x) - m/B)])
  simp only [Pi.add_apply] at h
  rw [integral_add hw (hs.const_mul _), integral_const_mul, hFourier, integral_const,
    probReal_univ, one_smul] at h
  have pos := div_pos hm hB
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left lower pos.le]
  · nlinarith [sq_pos_of_pos pos]

/-- Unit rest and unit tangential columns realize the two endpoints of the
local bound. Only the former could have all its probability at rest energy. -/
theorem speed_examples :
    spatialSq spinUp = 0 ∧ spatialSq ![(1:ℂ)/2, 1/2, -1/2, -1/2] = 1 ∧
    waveCurrent ![(1:ℂ)/2, 1/2, -1/2, -1/2] 0 = 1 := by
  norm_num [spatialSq, spinUp, waveCurrent, A, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]

/-- Finite mean energy suffices for a tube residence estimate. μ is spacetime
volume in the tube divided by the observation time. The low-energy estimate
comes from temporal Plancherel and the high-energy estimate from conservation
of spatial norm, as derived in the paper. The splitting energy is √N / δ. -/
theorem residence_bound {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    (μ : Measure X) (u v : X → V) {δ N L H : ℝ} (hδ : 0 < δ) (hN : 0 < N)
    (hu : Integrable (fun x => ‖u x‖ ^ 2) μ) (hv : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (hs : Integrable (fun x => ‖u x + v x‖ ^ 2) μ)
    (low : (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ δ ^ 2 / N * (Real.sqrt N / δ) * L)
    (high : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ H / (Real.sqrt N / δ)) :
    (∫ x, ‖u x + v x‖ ^ 2 ∂μ) ≤ 2 * δ * (L + H) / Real.sqrt N := by
  have h := integral_mono hs ((hu.add hv).const_mul 2) (by
    intro x
    change ‖u x + v x‖ ^ 2 ≤ 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2)
    have t := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u x) (v x)) 2
    nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hu hv] at h
  calc
    _ ≤ 2 * (δ ^ 2 / N * (Real.sqrt N / δ) * L + H / (Real.sqrt N / δ)) :=
      h.trans (mul_le_mul_of_nonneg_left (add_le_add low high) (by norm_num))
    _ = _ := by
      have ht := Real.sqrt_pos.mpr hN
      field_simp
      nlinarith [congrArg (fun x => δ * L * x) (Real.sq_sqrt hN.le),
        congrArg (fun x => L * x) (Real.sq_sqrt hN.le)]

end Zitter.PositiveRing
