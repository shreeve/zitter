/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TotalStress
import Zitter.InteractionScaling

/-!
# Signed total energy and mean squared speed

Combine the recurrent trace with the pointwise matrix Fierz identity.
Both the speed contribution and the two remaining squares are integrated
against space-time volume. No probability law other than the actual wave
is supplied. At a node all three contributions are zero.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle PositiveRing MeasureTheory Set Filter

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col

/-- ρ times the squared speed, with the value zero where ρ = 0. -/
def speedDensity (u : Col) : ℝ := spatialSq u / waveCurrent u 0

/-- Two nonnegative terms, pseudoscalar and centred scalar, left
after the current term in the space-time Fierz decomposition. -/
def scalarRemainder (m E : ℝ) (u : Col) : ℝ :=
  ((m * (2 * (star (u 0) * u 2 + star (u 1) * u 3).im))^2 +
    (m * scalarDensity u - E * waveCurrent u 0)^2) / waveCurrent u 0

theorem density_nonneg (u : Col) : 0 ≤ waveCurrent u 0 :=
  (norm_nonneg _).trans (causal_current u)

theorem scalar_le_density (u : Col) : |scalarDensity u| ≤ waveCurrent u 0 := by
  have e := current_square u
  rw [Q_apply] at e
  rw [← sq_le_sq₀ (abs_nonneg _) (density_nonneg _), sq_abs]
  linarith [sq_nonneg (waveCurrent u 1), sq_nonneg (waveCurrent u 2), sq_nonneg (waveCurrent u 3),
    sq_nonneg (2 * (star (u 0) * u 2 + star (u 1) * u 3).im)]

theorem speed_range (u : Col) : 0 ≤ speedDensity u ∧ speedDensity u ≤ waveCurrent u 0 := by
  have h := density_nonneg u
  have e := current_square u
  rw [Q_apply] at e
  unfold speedDensity spatialSq
  dsimp only
  rcases h.eq_or_lt with hz | hp
  · simp [← hz]
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_⟩
  nlinarith [sq_nonneg (scalarDensity u), sq_nonneg (2 * (star (u 0) * u 2 + star (u 1) * u 3).im)]

theorem speed_density_examples :
    speedDensity 0 = 0 ∧ speedDensity ![1, 0, 0, 0] = 0 ∧
    speedDensity ![1, 0, 0, -1] = 2 ∧
    scalarRemainder 1 1 ![1, 0, 0, 0] = 0 ∧ scalarRemainder 1 1 ![0, 0, 1, 0] = 4 := by
  norm_num [speedDensity, scalarRemainder, scalarDensity, spatialSq, waveCurrent,
    CorrelationCircle.B, A, standardCoeffs, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Exact local accounting, including the nodes where division is totalized. -/
theorem speed_split (m E : ℝ) (u : Col) :
    m^2 * speedDensity u + scalarRemainder m E u =
      (m^2 + E^2) * waveCurrent u 0 - 2*m*E * scalarDensity u := by
  have e := current_square u
  rw [Q_apply] at e
  unfold speedDensity spatialSq scalarRemainder
  dsimp only
  by_cases h : waveCurrent u 0 = 0
  · have hs := scalar_le_density u
    rw [h, abs_nonpos_iff] at hs
    simp [h, hs]
  field_simp
  linear_combination -m^2 * e

theorem remainder_nonneg (m E : ℝ) (u : Col) : 0 ≤ scalarRemainder m E u :=
  div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (density_nonneg u)

/-- Space-time profile on the product measure used in the virial theorem. -/
def profile (ψ : Spinor) (z : ℝ × Space) : Col := ψ (slice z.1 z.2)

variable {ψ : Spinor} {P : ℝ}

theorem profile_continuous (hψ : Continuous ψ) : Continuous (profile ψ) := by
  apply hψ.comp (f := fun z : ℝ × Space => slice z.1 z.2)
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp only [slice] <;> fun_prop

theorem current_continuous (i : Fin 4) : Continuous (fun u : Col => waveCurrent u i) := by
  simp only [← current_entry, Matrix.mulVec, dotProduct]
  fun_prop

theorem scalar_continuous : Continuous (fun u : Col => scalarDensity u) := by
  unfold scalarDensity Matrix.mulVec dotProduct
  fun_prop

theorem profile_charge (ψ : Spinor) (t : ℝ) :
    (∫ x, waveCurrent (profile ψ (t, x)) 0) = chargeAt ψ t := by
  have e (x : Space) : slice t x = Fin.cons (α := fun _ => ℝ) t x := by
    ext i
    fin_cases i <;> rfl
  simp only [profile, e]
  rfl

theorem slab_charge (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P) :
    Integrable (fun z => waveCurrent (profile ψ z) 0) (slab P) ∧
    (∫ z, waveCurrent (profile ψ z) 0 ∂slab P) = P := by
  have n (t : ℝ) : (∫ x, waveCurrent (profile ψ (t, x)) 0) = 1 :=
    (profile_charge ψ t).trans (charge t)
  have hi : Integrable (fun z => waveCurrent (profile ψ z) 0) (slab P) := by
    unfold slab
    have h : Continuous (fun z => waveCurrent (profile ψ z) 0) :=
      (current_continuous 0).comp (profile_continuous hψ)
    rw [integrable_prod_iff h.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => Integrable.of_integral_ne_zero
      ((n t).trans_ne one_ne_zero), ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _), n]
    exact integrable_const _
  refine ⟨hi, ?_⟩
  simpa only [mul_one] using slab_constant hp.le hi (C := 1) (fun t _ => n t)

theorem scalar_integrable (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P) :
    Integrable (fun z => scalarDensity (profile ψ z)) (slab P) :=
  (slab_charge hψ charge hp).1.mono' (scalar_continuous.comp
    (profile_continuous hψ)).aestronglyMeasurable (Eventually.of_forall fun z =>
      scalar_le_density (profile ψ z))

theorem speed_integrable (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P) :
    Integrable (fun z => speedDensity (profile ψ z)) (slab P) := by
  have c (i) : Continuous (fun z => waveCurrent (profile ψ z) i) :=
    (current_continuous i).comp (profile_continuous hψ)
  have mv : Measurable (fun z => speedDensity (profile ψ z)) :=
    (((c 1).pow 2).add ((c 2).pow 2) |>.add ((c 3).pow 2)).measurable.div (c 0).measurable
  apply (slab_charge hψ charge hp).1.mono' mv.aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (speed_range _).1]
  exact (speed_range _).2

variable {m E q : ℝ} {a : Spacetime → Spacetime}

/-- Fierz decomposition on a finite slab. Here E is the mean integrated
scalar multiplied by m. No dynamics or return is needed in this step. -/
theorem slab_split (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (e : P * E = m * ∫ z, scalarDensity (profile ψ z) ∂slab P) :
    P * (m^2 - E^2) = m^2 * (∫ z, speedDensity (profile ψ z) ∂slab P) +
      ∫ z, scalarRemainder m E (profile ψ z) ∂slab P := by
  obtain ⟨hi, n⟩ := slab_charge hψ charge hp
  have hs := scalar_integrable hψ charge hp
  have hv := speed_integrable hψ charge hp
  have split (z : ℝ × Space) : scalarRemainder m E (profile ψ z) =
      (m^2 + E^2) * waveCurrent (profile ψ z) 0 - 2*m*E * scalarDensity (profile ψ z) -
        m^2 * speedDensity (profile ψ z) := by linarith [speed_split m E (profile ψ z)]
  simp_rw [split]
  have hdif : Integrable (fun z => (m^2 + E^2) * waveCurrent (profile ψ z) 0 -
      2*m*E * scalarDensity (profile ψ z)) (slab P) :=
    (hi.const_mul _).sub (hs.const_mul _)
  rw [integral_sub hdif (hv.const_mul _),
    integral_sub (hi.const_mul _) (hs.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, n]
  linear_combination -2*E * e

/-- Integrated Fierz identity. The two terms on the right are
nonnegative and all integrability follows from charge normalization. -/
theorem recurrent_split (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    P * (m^2 - E^2) = m^2 * (∫ z, speedDensity (profile ψ z) ∂slab P) +
      ∫ z, scalarRemainder m E (profile ψ z) ∂slab P := by
  have e := recurrent_energy eq src ha hψ hd hp ret
  rw [energy] at e
  exact slab_split hψ.continuous charge hp e

/-- Neither frequency signs nor a spectral decomposition enter the estimate.
Mean squared speed is charge-weighted and averaged in time over the return. -/
theorem recurrent_speed (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    E^2 + m^2 * ((∫ z, speedDensity (profile ψ z) ∂slab P) / P) ≤ m^2 := by
  have hr : 0 ≤ ∫ z, scalarRemainder m E (profile ψ z) ∂slab P :=
    integral_nonneg fun _ => remainder_nonneg _ _ _
  have h := recurrent_split eq src ha hψ charge hd hp ret energy
  rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hp]
  linarith

end Zitter.SelfField
