/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RulerGauss
import Zitter.FieldIncrement

/-!
# Transport of a single ruler reading

For the same radial test that constrains the field by Gauss's law,
the continuity equation bounds changes by the integrated spatial
current. There is no hypothesis on the spatial moments of the wave.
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
variable {k Q u : ℝ}

/-- A smooth weighted charge at a single time and inverse length. -/
def rulerReading (ψ : Spinor) (t k : ℝ) : ℝ :=
  weightedCharge (fun x => waveCurrent (profile ψ (t, x)) 0) k

/-- For every normalized slice the half-reading really occurs, while
both larger and smaller readings are possible at positive scales. -/
theorem ruler_crosses_half {t : ℝ} (hn : chargeAt ψ t = 1) :
    ∃ k : ℝ, 0 < k ∧ rulerReading ψ t k = 1/2 ∧
      rulerReading ψ t (2*k) < 1/2 ∧ 1/2 < rulerReading ψ t (k/2) := by
  have h := (profile_charge ψ t).trans hn
  obtain ⟨k, ⟨hk, eq⟩, _⟩ := weightedCharge_unique h (fun _ => density_nonneg _)
    (u := 1/2) (by norm_num) (by norm_num)
  have dec := weightedCharge_strict h (fun _ => density_nonneg _)
  exact ⟨k, hk, eq, (dec hk.le (show 0 ≤ 2*k by positivity) (by linarith)).trans_eq eq,
    eq.symm.trans_lt (dec (show 0 ≤ k/2 by positivity) hk.le (by linarith))⟩

/-- A detector cannot lose more charge than its slope times the
total travel, even if the wave has no finite first moment. -/
theorem ruler_transport_sharp (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P) (hq : 0 ≤ Q) (le : Q ≤ P)
    (hk : 0 < k) :
    |rulerReading ψ Q k - rulerReading ψ 0 k| ≤ 3 * Real.sqrt 3 * k / 8 * travel ψ P := by
  by_contra! h
  obtain ⟨ε, he, bad⟩ : ∃ ε : ℝ, 0 < ε ∧ 3 * Real.sqrt 3 * k / 8 * travel ψ P + ε <
      |rulerReading ψ Q k - rulerReading ψ 0 k| := by
    obtain ⟨v, hv, hv'⟩ := exists_between h
    exact ⟨_, sub_pos.mpr hv, by rwa [add_sub_cancel]⟩
  obtain ⟨f, hf, cp, test, grad, _⟩ := radialWeight_tests_sharp hk he
  have j := abs_le.mp (transport_euclidean eq hψ charge hp hq le hf cp (by positivity) grad)
  have b (t : ℝ) := weight_test_bounds ((profile_charge ψ t).trans (charge t))
    (fun _ => density_nonneg _) hf.continuous test
  apply bad.not_ge
  unfold rulerReading
  rw [abs_le]
  constructor <;> linarith only [b Q, b 0, j]


theorem ruler_transport (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P) (hq : 0 ≤ Q) (le : Q ≤ P)
    (hk : 0 < k) :
    |rulerReading ψ Q k - rulerReading ψ 0 k| ≤ 2*k/3 * travel ψ P := by
  exact (ruler_transport_sharp eq hψ charge hp hq le hk).trans
    (mul_le_mul_of_nonneg_right (slope_rational hk) (travel_nonneg ψ P))

/-- Cost over a subinterval from just one initial reading. The
lower bound u includes a possible loss from transport. -/
theorem ruler_cost (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 1 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hq : 0 ≤ Q) (le : Q < P) (hk : 0 < k) (hu : 0 ≤ u)
    (read : u + 2 * k / 3 * travel ψ P ≤ rulerReading ψ 0 k)
    (he : Integrable (fieldDensity a) (slabBetween Q P)) :
    k*q^2*u^2 * (P-Q) ≤ π^2 * ∫ z, fieldDensity a z ∂slabBetween Q P := by
  have hp := hq.trans_lt le
  let c := k*q^2*u^2
  have hi : Integrable (fun _ : ℝ => c) (volume.restrict (Ioc Q P)) := integrable_const _
  have ci : (∫ _ : ℝ in Ioc Q P, c) = c * (P-Q) := by
    rw [← intervalIntegral.integral_of_le le.le, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
  rw [← ci, integral_prod _ he, ← integral_const_mul]
  apply integral_mono_ae hi (he.integral_prod_left.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, he.prod_right_ae] with t ht hte
  have d := (abs_le.mp (ruler_transport eq hψ charge hp (hq.trans ht.1.le) ht.2 hk)).1
  have r : u ≤ rulerReading ψ t k := by linarith only [read, d]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu r 2)
    (by positivity : 0 ≤ k*q^2)).trans (weighted_gauss src ha t (charge t) hk hte)

/-- Inverse length k reads at least half initially. A detector of
length 1/k + 4J(P) retains a third up to time P. This gives explicit
coefficients in the multiscale bound. -/
theorem expanding_ruler (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 1 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hk : 0 < k) (read : 1 / 2 ≤ rulerReading ψ 0 k) (hq : 0 ≤ Q) (le : Q < P)
    (he : Integrable (fieldDensity a) (slabBetween Q P)) :
    q^2/(9*π^2) * (P-Q) ≤ (1/k + 4*travel ψ P) *
      ∫ z, fieldDensity a z ∂slabBetween Q P := by
  let R := 1/k + 4*travel ψ P
  have j := travel_nonneg ψ P
  have hr : 0 < R := by unfold R; positivity
  have h : 1/R ≤ k := by
    rw [div_le_iff₀ hr]
    unfold R
    rw [mul_add, mul_one_div, div_self hk.ne']
    exact le_add_of_nonneg_right (by positivity)
  have dec := (weightedCharge_strict ((profile_charge ψ 0).trans (charge 0))
    (fun _ => density_nonneg _)).antitoneOn
  have half : 1/2 ≤ rulerReading ψ 0 (1/R) :=
    read.trans (dec (show 0 ≤ 1/R by positivity) hk.le h)
  have one : 1/3 + 2*(1/R)/3 * travel ψ P ≤ rulerReading ψ 0 (1/R) := by
    apply le_trans _ half
    field_simp
    unfold R
    linarith only [show 0 < 1/k by positivity]
  have c := ruler_cost eq src ha hψ charge hq le (by positivity) (by norm_num) one he
  change _ ≤ R * _
  field_simp at c ⊢
  linarith only [c]

end Zitter.SelfField
