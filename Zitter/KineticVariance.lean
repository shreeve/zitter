/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ColumnVariance
import Zitter.MovingCharge

/-!
# The spatial kinetic contribution to a time-dependent Dirac energy

For normalized waves with square-integrable spatial Dirac action on
the observation slab, the displacement divergence integrates to zero.
The resulting projection estimate controls the signed spatial kinetic
energy by the variance of β and the mean square of the spatial action.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B

/-- Squared Euclidean length of the spatial Dirac action, on a time slab. -/
def actionDensity (q : ℝ) (a : Pot) (ψ : Spinor) (z : ℝ × Space) : ℝ :=
  waveCurrent (profile (spatialAction q a ψ) z) 0

theorem action_continuous (ha : Continuous a) (hψ : ContDiff ℝ 2 ψ) (q : ℝ) :
    Continuous (spatialAction q a ψ) := by
  have hi (i) : Continuous (kineticColumn q a ψ i) := by
    have c := hψ.continuous
    have d := (smooth_partial hψ i).continuous
    exact ((continuous_const (y := Complex.I)).smul d).sub
      (((continuous_const (y := q * η i)).mul ((continuous_apply i).comp ha)).smul c)
  unfold spatialAction
  apply Continuous.neg
  apply continuous_finsetSum
  intro i _
  refine Continuous.comp (g := (currentMatrix i.succ).mulVec) ?_ (hi i.succ)
  unfold Matrix.mulVec dotProduct
  fun_prop

private theorem pair_integrable {u v : ℝ × Space → Col}
    (cu : Continuous u) (cv : Continuous v)
    (hu : Integrable (fun z => waveCurrent (u z) 0) (slab P))
    (hv : Integrable (fun z => waveCurrent (v z) 0) (slab P)) :
    Integrable (fun z => columnPair (u z) (v z)) (slab P) := by
  have c : Continuous (fun z => columnPair (u z) (v z)) := by
    unfold columnPair dotProduct
    fun_prop
  apply (hu.add hv).mono' c.aestronglyMeasurable
  filter_upwards with z
  rw [Pi.add_apply, Real.norm_eq_abs]
  linarith only [columnPair_bound (u z) (v z), abs_nonneg (columnPair (u z) (v z))]

private theorem flux_integrable (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (t : ℝ) (i : Fin 3) : Integrable (fun x => displacementFlux i (ψ (slice t x))) := by
  have hi : Integrable (fun x => waveCurrent (profile ψ (t, x)) 0) :=
    Integrable.of_integral_ne_zero (((profile_charge ψ t).trans (charge t)).trans_ne one_ne_zero)
  have c := (displacementFlux_smooth i).continuous.comp (hψ.comp (smooth_slice t).continuous)
  apply hi.mono' c.aestronglyMeasurable
  filter_upwards with x
  change ‖displacementFlux i (ψ (slice t x))‖ ≤ waveCurrent (ψ (slice t x)) 0
  rw [Real.norm_eq_abs]
  linarith only [displacementFlux_bound i (ψ (slice t x)),
    abs_nonneg (displacementFlux i (ψ (slice t x)))]

/-- Orthogonality on a finite slab. This holds off shell, including
for arbitrary time-dependent potentials. -/
theorem displacement_cancel (ha : Continuous a) (hψ : ContDiff ℝ 2 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P)) :
    Integrable (fun z => columnPair (β₀.mulVec (profile ψ z))
      (profile (spatialAction q a ψ) z)) (slab P) ∧
    (∫ z, columnPair (β₀.mulVec (profile ψ z)) (profile (spatialAction q a ψ) z) ∂slab P) =
      0 := by
  let u (z) := β₀.mulVec (profile ψ z)
  have cu : Continuous u := by
    refine Continuous.comp (g := β₀.mulVec) ?_ (profile_continuous hψ.continuous)
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hu : Integrable (fun z => waveCurrent (u z) 0) (slab P) := by
    simp only [u, beta_density]
    exact (slab_charge hψ.continuous charge hp).1
  have hi := pair_integrable cu (profile_continuous (action_continuous ha hψ q)) hu hv
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine Eq.trans ?_ (integral_zero (μ := volume.restrict (Ioc (0:ℝ) P)) (G := ℝ))
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with t ht
  have smooth : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  exact spatial_divergence_zero
    (fun i => (displacementFlux_smooth i).comp (smooth.comp (smooth_slice t)))
    (flux_integrable hψ.continuous charge t) ht (displacement_divergence smooth q a t)

/-- Integrated kinetic energy on a slab. No condition on the wave
beyond smoothness, normalization and finite mean-square action. -/
theorem kinetic_variance (ha : Continuous a) (hψ : ContDiff ℝ 2 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P)) {s : ℝ}
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s) :
    Integrable (fun z => columnPair (profile ψ z)
      (profile (spatialAction q a ψ) z)) (slab P) ∧
    ((∫ z, columnPair (profile ψ z) (profile (spatialAction q a ψ) z) ∂slab P) / P)^2 ≤
      (1 - s^2) * ((∫ z, actionDensity q a ψ z ∂slab P) / P) := by
  obtain ⟨hu, n⟩ := slab_charge hψ.continuous charge hp
  obtain ⟨hj, hj'⟩ := displacement_cancel ha hψ charge hp hv
  have hi := pair_integrable (profile_continuous hψ.continuous)
    (profile_continuous (action_continuous ha hψ q)) hu hv
  refine ⟨hi, ?_⟩
  have w := column_variance hu hv (scalar_integrable hψ.continuous charge hp) hi hj n
    (((div_eq_iff hp.ne').mp sc).trans (mul_comm s P)) hj'
  rw [div_pow, div_le_iff₀ (by positivity)]
  refine w.trans_eq ?_
  unfold actionDensity
  field_simp

/-- Exact mean field energy split on a finite slab. -/
theorem field_action_balance (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P)) {s E : ℝ}
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    Integrable (fieldDensity a) (slab P) ∧
    E - m*s - (∫ z, fieldDensity a z ∂slab P) / P =
      ((∫ z, columnPair (profile ψ z)
      (profile (spatialAction q a ψ) z) ∂slab P) / P) := by
  obtain ⟨hi, _⟩ := kinetic_variance ha.continuous hψ charge hp hv sc
  have hc := coupled_conserved eq src ha hψ fun i j => (hd i j).smooth
  have ht := (hd 0 0).bulk P hp.le
  have hs := scalar_integrable hψ.continuous charge hp
  have tot := slab_constant hp.le ht fun _ => decaying_energy hd hc
  rw [energy] at tot
  have split : fieldDensity a = fun z => totalStress q a ψ 0 0 z.1 z.2 -
      m * scalarDensity (profile ψ z) -
      columnPair (profile ψ z) (profile (spatialAction q a ψ) z) := by
    funext z
    rw [totalStress, matter_energy_split eq (hψ.differentiable (by decide))]
    unfold fieldDensity profile
    ring
  rw [split]
  have h : Integrable (fun z => totalStress q a ψ 0 0 z.1 z.2 -
      m * scalarDensity (profile ψ z)) (slab P) := ht.sub (hs.const_mul m)
  refine ⟨h.sub hi, ?_⟩
  rw [integral_sub h hi, integral_sub ht (hs.const_mul _), integral_const_mul, tot,
    sub_div, sub_div, mul_div_cancel_left₀ _ hp.ne', mul_div_assoc, sc,
    sub_sub_cancel]

/-- The energy left after subtracting the mass times the mean scalar
and the mean field energy is controlled by the spatial action. Valid on
every finite slab, with no return or uniform bound in time. -/
theorem field_variance (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P)) {s E : ℝ}
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    Integrable (fieldDensity a) (slab P) ∧
    (E - m*s - (∫ z, fieldDensity a z ∂slab P) / P)^2 ≤
      (1 - s^2) * ((∫ z, actionDensity q a ψ z ∂slab P) / P) := by
  obtain ⟨he, e⟩ := field_action_balance eq src ha hψ charge hd hp hv sc energy
  rw [e]
  exact ⟨he, (kinetic_variance ha.continuous hψ charge hp hv sc).2⟩

end Zitter.SelfField
