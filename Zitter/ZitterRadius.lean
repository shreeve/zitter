/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChargeGap

/-!
# What if a pulsing source is as small as the proposed orbit?

The ball has radius 1/(2m). Its center can follow the wave. In
rationalized units its mean field-energy cost in units of m is at
least a U² with a = q²/(4π) and U the average charge fraction. The
estimates make the kinetic assumption explicit.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

open Real
variable {E U L : ℝ}

/-- A core of size 1/(2m) costs a U² in units of bare mass, even
if the core changes location at every instant. -/
theorem zitter_field_cost (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (he : Integrable (fieldDensity a) (slab P)) (hm : 0 < m)
    (y : ℝ → Space) (S : Set (ℝ × Space)) (hs : MeasurableSet S)
    (sub : ∀ z ∈ S, radius3 (z.2 - y z.1) ≤ 1 / (2 * m))
    (u : (∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P = U) :
    q^2/(4*π) * U^2 * m ≤ (∫ z, fieldDensity a z ∂slab P) / P := by
  have h := moving_ball_charge src ha hψ charge hp he (by positivity) y S hs sub
  rw [u] at h
  field_simp at h ⊢
  linarith only [h]

/-- Under a return of the momentum density, retaining a charge
fraction U at the zitter radius requires a gap in the energy or
a large mean square spatial action. All terms are dimensionless. -/
theorem recurrent_zitter_gap (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (y : ℝ → Space) (S : Set (ℝ × Space)) (hs : MeasurableSet S)
    (sub : ∀ z ∈ S, radius3 (z.2 - y z.1) ≤ 1 / (2 * m))
    (u : (∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P = U)
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x) :
    (q^2/(4*π))^2 * U^4 ≤ (1 - (E/m)^2) *
      (((∫ z, actionDensity q a ψ z ∂slab P) / P) / m^2) := by
  have h := recurrent_charge_gap eq src ha hψ charge hd hp hv ret energy
    (by positivity) y S hs sub u
  field_simp at h ⊢
  linarith only [h]

/-- At full absolute energy m, if the spatial action has mean
square at most L m², a core at the zitter radius forces a trace gap
during this very interval. -/
theorem zitter_trace_gap (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (y : ℝ → Space) (S : Set (ℝ × Space)) (hs : MeasurableSet S)
    (sub : ∀ z ∈ S, radius3 (z.2 - y z.1) ≤ 1 / (2 * m))
    (u : (∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P = U)
    (sat : |E| = m) (hl : 0 < L)
    (bound : (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * m ^ 2 * P) :
    m * (q^2/(4*π))^2 * U^4 / (2*(1+L)) * P ≤ traceGap m E ψ P := by
  obtain ⟨he, w⟩ := field_traceGap eq src ha hψ charge hd hp hv
    (by positivity) bound energy hm sat
  have h := zitter_field_cost src ha hψ.continuous charge hp he hm y S hs sub u
  have s := pow_le_pow_left₀ (by positivity) h 2
  have k := (mul_le_mul_of_nonneg_left s hm.le).trans w
  field_simp at k ⊢
  linarith only [k]


/-- If a core of positive average charge persists at full energy,
some diagonal stress must lie far from the origin. No exact return,
circulation or speed floor is assumed. -/
theorem zitter_stress_escape (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (y : ℝ → Space) (S : Set (ℝ × Space)) (hs : MeasurableSet S)
    (sub : ∀ z ∈ S, radius3 (z.2 - y z.1) ≤ 1 / (2 * m))
    (u : (∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P = U)
    (sat : |E| = m) (hl : 0 < L) (hq : q ≠ 0) (hu : 0 < U)
    (bound : (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * m ^ 2 * P)
    {B K : ℝ} (hb : 0 < B) (hk : 0 < K)
    (change : momentumChange (totalStress q a ψ) P ≤ B)
    (size : diagonalSize (totalStress q a ψ) P ≤ K * P) :
    let ε := m * (q^2/(4*π))^2 * U^4 / (2*(1+L))
    ε * P / 4 ≤ outerStress (totalStress q a ψ) P (√(ε/(2*K)) * (ε*P/(4*B))) := by
  intro ε
  have gap := zitter_trace_gap eq src ha hψ charge hd hp hv energy hm y S hs sub u sat hl bound
  have hc := coupled_conserved eq src ha hψ fun i j => (hd i j).smooth
  refine stress_escape hd hc hp hb hk (by unfold ε; positivity : 0 < ε) change size
    (s := fun z => m * scalarDensity (profile ψ z))
    (coupled_trace eq (hψ.differentiable (by decide))) ?_
  rw [energy, integral_const_mul]
  exact gap

/-- Numerical example of the recurrent bound. If at least half the
charge fits in the moving ball and the squared action averages at
most m², the fractional energy deficit is at least a²/32. -/
theorem half_charge_gap (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (y : ℝ → Space) (S : Set (ℝ × Space)) (hs : MeasurableSet S)
    (sub : ∀ z ∈ S, radius3 (z.2 - y z.1) ≤ 1 / (2 * m))
    (u : (∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P = U)
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (half : 1 / 2 ≤ U)
    (bound : (∫ z, actionDensity q a ψ z ∂slab P) ≤ m ^ 2 * P) :
    (q^2/(4*π))^2 / 32 ≤ 1 - |E|/m := by
  have h := recurrent_zitter_gap eq src ha hψ charge hd hp hv energy hm y S hs sub u ret
  let x := |E|/m
  let g := q^2/(4*π)
  let v := ((∫ z, actionDensity q a ψ z ∂slab P) / P) / m^2
  have b : v ≤ 1 := (div_le_one (by positivity : 0 < m^2)).mpr ((div_le_iff₀ hp).mpr bound)
  have hx : x^2 = (E/m)^2 := by unfold x; rw [div_pow, sq_abs, ← div_pow]
  rw [← hx] at h
  have t : 0 ≤ 1 - x^2 := by
    have p := (recurrent_speed eq src ha hψ charge hd hp ret energy)
    have w : 0 ≤ (∫ z, speedDensity (profile ψ z) ∂slab P) / P :=
      div_nonneg (integral_nonneg fun z => (speed_range _).1) hp.le
    rw [hx, div_pow, sub_nonneg, div_le_one (by positivity)]
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) w)).trans p
  have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) half 4) (sq_nonneg g)
  have fin := s.trans (h.trans (mul_le_of_le_one_right t b))
  change g^2 / 32 ≤ 1 - x
  linarith only [fin, sq_nonneg (1-x)]


end Zitter.SelfField
