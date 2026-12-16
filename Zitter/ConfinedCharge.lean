/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChargeGap

/-!
# Can a moving core keep the charge at full absolute energy?

Sublinear stress confinement makes the mean trace gap vanish. With
bounded mean-square spatial Dirac action, equality of |E| and m then
forces the time average of field energy to zero. No fixed-size moving
region can retain a positive average share of nonzero charge.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {B K L E R ε : ℝ}

/-- The absolute trace error per unit time tends to zero. -/
theorem confined_trace (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hb : 0 < B) (hk : 0 < K)
    (change : ∀ P : ℝ, 0 < P → momentumChange (totalStress q a ψ) P ≤ B)
    (size : ∀ P : ℝ, 0 < P → diagonalSize (totalStress q a ψ) P ≤ K * P)
    (tail : ∀ c : ℝ, 0 < c → Tendsto
      (fun P => outerStress (totalStress q a ψ) P (c*P) / P) atTop (𝓝 0))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    Tendsto (fun P => traceGap m E ψ P / P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  have hc := coupled_conserved eq src ha hψ fun i j => (hd i j).smooth
  let c := Real.sqrt (r/(2*K)) * (r/(4*B))
  have h := (tail c (by unfold c; positivity)).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < r/4))
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with P ht hp
  have d : 0 ≤ traceGap m E ψ P / P := div_nonneg (abs_nonneg _) hp.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg d, div_lt_iff₀ hp]
  by_contra! gap
  have w := stress_escape hd hc hp hb hk hr (change P hp) (size P hp)
    (s := fun z => m * scalarDensity (profile ψ z))
    (coupled_trace eq (hψ.differentiable (by decide))) (by
      rw [energy, integral_const_mul]
      exact gap)
  rw [show Real.sqrt (r/(2*K)) * (r*P/(4*B)) = c*P by unfold c; ring] at w
  linarith [(div_lt_iff₀ hp).mp ht]

/-- The mean field energy vanishes if the mean trace gap vanishes
at full absolute energy and the squared action remains bounded in mean. -/
theorem field_energy_vanishes (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hl : 0 < L)
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (sat : |E| = m)
    (trace : Tendsto (fun P => traceGap m E ψ P / P) atTop (𝓝 0)) :
    Tendsto (fun P => (∫ z, fieldDensity a z ∂slab P) / P) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  have h := trace.const_mul (2 * (m^2+L))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : 0 < m*r^2)),
    eventually_gt_atTop (0 : ℝ)] with P ht hp
  obtain ⟨hv, bound⟩ := action P hp
  have w := (field_traceGap eq src ha hψ charge hd hp hv hl bound energy hm sat).2
  rw [Real.dist_eq, sub_zero]
  exact abs_lt_of_sq_lt_sq ((mul_lt_mul_iff_right₀ hm).mp (w.trans_lt ht)) hr.le

/-- Uniform over every trajectory, including choices depending on P.
Only the region S must be measurable. -/
theorem confined_charge_vanishes (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hb : 0 < B) (hk : 0 < K)
    (change : ∀ P : ℝ, 0 < P → momentumChange (totalStress q a ψ) P ≤ B)
    (size : ∀ P : ℝ, 0 < P → diagonalSize (totalStress q a ψ) P ≤ K * P)
    (tail : ∀ c : ℝ, 0 < c → Tendsto
      (fun P => outerStress (totalStress q a ψ) P (c*P) / P) atTop (𝓝 0))
    (hl : 0 < L)
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E)
    (hm : 0 < m) (hq : q ≠ 0) (sat : |E| = m) (hr : 0 < R) (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ (y : ℝ → Space) (S : Set (ℝ × Space)), MeasurableSet S →
      (∀ z ∈ S, ‖z.2 - y z.1‖ ≤ R) →
      (∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P < ε := by
  obtain ⟨D, _, h⟩ := charge_traceGap eq src ha hψ charge hd hl energy hm hq sat
  have w := (confined_trace eq src ha hψ hd hb hk change size tail energy).const_mul (D * R^2)
  rw [mul_zero] at w
  filter_upwards [w.eventually (gt_mem_nhds (by positivity : 0 < ε^4)),
    eventually_gt_atTop (0 : ℝ)] with P ht hp y S hs sub
  obtain ⟨hv, b⟩ := action P hp
  by_contra! bad
  exact (h hp hv b hr y S hs sub).trans_lt ht |>.not_ge (pow_le_pow_left₀ hε.le bad 4)

end Zitter.SelfField
