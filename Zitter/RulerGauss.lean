/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RulerCutoff

/-!
# Field energy measured with the same external ruler

Given one weighted charge measurement U at inverse length k,
Maxwell's equation alone enforces π² times the field energy ≥ k q² U².
Only the unit charge and the field energy must be integrable.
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

variable {k ε : ℝ} {ρ f : Space → ℝ}

/-- Error of a compact radial test on any nonnegative unit density. -/
theorem weight_test_bounds (hn : (∫ x, ρ x) = 1) (hp : ∀ x, 0 ≤ ρ x)
    (hc : Continuous f) (w : ∀ x, 0 ≤ f x ∧ f x ≤ radialWeight k x ∧
      radialWeight k x - ε ≤ f x) :
    weightedCharge ρ k - ε ≤ (∫ x, f x * ρ x) ∧ (∫ x, f x * ρ x) ≤ weightedCharge ρ k := by
  have hi := Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)
  have g : Integrable (fun x => f x * ρ x) :=
    hi.bdd_mul hc.aestronglyMeasurable (c := 1) (Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (w x).1).trans_le ((w x).2.1.trans (radialWeight_range _ _).2))
  have hw := weightedCharge_integrable hi k
  refine ⟨?_, integral_mono g hw (fun x => mul_le_mul_of_nonneg_right (w x).2.1 (hp x))⟩
  have j : (∫ x, radialWeight k x * ρ x - ε * ρ x) = weightedCharge ρ k - ε := by
    rw [integral_sub hw (hi.const_mul ε), integral_const_mul, hn, mul_one, weightedCharge]
  rw [← j]
  apply integral_mono (hw.sub (hi.const_mul _)) g
  intro x
  change radialWeight k x * ρ x - ε * ρ x ≤ _
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (w x).2.2 (hp x)

/-- Direct square estimate at an independently prescribed inverse
length. No Dirac equation, stationarity or spatial symmetry. -/
theorem weighted_gauss (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (t : ℝ) (charge : chargeAt ψ t = 1) (hk : 0 < k)
    (he : Integrable (fun x => radiationStress a 0 0 (slice t x))) :
    let U := weightedCharge (fun x => waveCurrent (ψ (slice t x)) 0) k
    k*q^2 * U^2 ≤ π^2 * ∫ x, radiationStress a 0 0 (slice t x) := by
  let ρ (x) := waveCurrent (ψ (slice t x)) 0
  let U := weightedCharge ρ k
  let F := ∫ x, radiationStress a 0 0 (slice t x)
  have hn : (∫ x, ρ x) = 1 := (profile_charge ψ t).trans charge
  have pos : 0 ≤ U := integral_nonneg fun x =>
    mul_nonneg (radialWeight_range _ x).1.le (density_nonneg _)
  let v := 2*k*q*U/π^2
  have pv : 0 ≤ v*q := by
    unfold v
    rw [div_mul_eq_mul_div, mul_right_comm, mul_assoc (2*k) q, ← sq q]
    positivity
  have main : 2*(v*q)*U ≤ v^2 * (π^2/(2*k)) + 2*F := by
    have tend : Tendsto (fun e => 2*(v*q)*(U-e)) (𝓝[>] (0:ℝ)) (𝓝 (2*(v*q)*U)) := by
      have c : Continuous (fun e => 2*(v*q)*(U-e)) := by fun_prop
      simpa only [sub_zero] using (c.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    apply le_of_tendsto tend
    filter_upwards [self_mem_nhdsWithin] with e he'
    obtain ⟨f, hf, cp, test, _, cost⟩ := radialWeight_tests hk he'
    have lo := (weight_test_bounds hn (fun x => density_nonneg _) hf.continuous test).1
    apply (mul_le_mul_of_nonneg_left lo (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) pv)).trans
    rw [← mul_assoc 2 v, mul_assoc (2*v)]
    exact (gauss_test src ha t he hf cp v).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left cost (sq_nonneg _)) _)
  change k*q^2 * U^2 ≤ π^2*F
  unfold v at main
  field_simp at main
  linarith only [main]

end Zitter.SelfField
