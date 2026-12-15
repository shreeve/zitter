/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FieldIncrement

/-!
# Cost of transport on a late interval

A smooth test stays inside a cube whose half-width is determined by
the initial wave and the integrated current. Gauss's law applies to
that portion of the charge on almost every slice. Integrate only
over the time interval being tested.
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
variable {Q R E : ℝ}

private theorem test_cost (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hr : 0 < R)
    {f : Space → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (out : ∀ x, R < ‖x‖ → f x = 0) (t : ℝ)
    (test : 1 / 2 ≤ ∫ x, f x * waveCurrent (profile ψ (t, x)) 0)
    (he : Integrable (fun x => fieldDensity a (t, x))) :
    q^2 / (32*π*√3) ≤ R * ∫ x, fieldDensity a (t, x) := by
  let u (x) := f x * waveCurrent (profile ψ (t, x)) 0
  have i : Integrable (fun x => waveCurrent (profile ψ (t, x)) 0) :=
    Integrable.of_integral_ne_zero (((profile_charge ψ t).trans (charge t)).trans_ne one_ne_zero)
  have ui : Integrable u := i.bdd_mul hf.aestronglyMeasurable (c := 1)
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le
      ((abs_of_nonneg (hn x)).trans_le (hb x)))
  have upper := charge_in_ball src ha hψ t he (show 0 < √3*R by positivity) 0 ui
    (fun x => mul_nonneg (hn _) (density_nonneg _))
    (fun x => mul_le_of_le_one_left (density_nonneg _) (hb x)) (by
      intro x hx
      rw [sub_zero] at hx
      have hx' := lt_of_mul_lt_mul_left (hx.trans_le (radius3_compare x).2) (sqrt_nonneg _)
      simp [u, out x hx'])
  rw [mul_pow] at upper
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) test 2) (sq_nonneg q)
  apply (div_le_iff₀ (by positivity)).mpr
  unfold u at upper
  linarith only [upper, w]

/-- The cube selected at time P supplies a lower field cost over
any subinterval (Q,P]. No kinetic assumption is required. -/
theorem transport_field (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 1 ψ) (charge : ∀ t, chargeAt ψ t = 1) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {Q P : ℝ}, 0 ≤ Q → Q < P →
      Integrable (fieldDensity a) (slabBetween Q P) →
      q^2 / (32*π*√3) * (P-Q) ≤ (A + C * travel ψ P) *
        ∫ z, fieldDensity a z ∂slabBetween Q P := by
  obtain ⟨A, C, ha₁, hc, h⟩ := transport_test eq hψ charge
  refine ⟨A, C, ha₁, hc, ?_⟩
  intro Q P hq le he
  have hp := hq.trans_lt le
  obtain ⟨f, hf, hn, hb, out, test⟩ := h P hp
  have hr := add_pos_of_pos_of_nonneg ha₁ (mul_nonneg hc.le (travel_nonneg ψ P))
  let c := q^2 / (32*π*√3)
  have hi : Integrable (fun _ : ℝ => c) (volume.restrict (Ioc Q P)) := integrable_const _
  have ci : (∫ _ : ℝ in Ioc Q P, c) = c * (P-Q) := by
    rw [← intervalIntegral.integral_of_le le.le, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
  rw [← ci, integral_prod _ he, ← integral_const_mul]
  apply integral_mono_ae hi (he.integral_prod_left.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, he.prod_right_ae] with t ht hte
  exact test_cost src ha hψ.continuous charge hr hf hn hb out t
    (test t ⟨hq.trans_lt ht.1, ht.2⟩) hte

end Zitter.SelfField
