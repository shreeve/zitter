/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RadiusCost

/-!
# A single observation can force an energy deficit

Return controls both the possible spreading of the density and
the attainable magnetic screening. Apply the time-averaged estimate
to a soft charge reading. Only the optional radius test requires a
moment, and only at the initial time.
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
variable {E k b u : ℝ}

/-- An initial smooth charge measurement gives a quantitative
lower bound on the spatial action. u can be any upper bound
on the rms speed allowed by the scalar projection. -/
theorem recurrent_uncertainty (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (hk : 0 < k) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (le : 1 - (E / m) ^ 2 ≤ u ^ 2)
    (read : b + 3 * k / 8 * (P * u) ≤ rulerReading ψ 0 k) :
    k * (b + 2*b^2) ≤
      (√(32/27) + √(256/27)*q^2 * u) * √((∫ z, actionDensity q a ψ z ∂slab P) / P) := by
  obtain ⟨he, _, _, f⟩ := return_limits eq src ha hψ charge hd hp hv ret energy hm
  have r : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = E/m := by
    have h := recurrent_energy eq src ha hψ hd hp ret
    rw [energy] at h
    rw [div_eq_div_iff hp.ne' hm.ne']
    unfold profile
    linarith only [h]
  have s := (speed_scalar hψ.continuous charge hp r).2
  have p := s.trans (mul_le_mul_of_nonneg_left le hp.le)
  apply (mean_uncertainty eq (ha.of_le (by decide)) hψ charge hp hv he hk hu hb p read).trans
  rw [add_mul, mul_assoc (√(256/27)*q^2)]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact f.trans (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨hu, le⟩) (sqrt_nonneg _))

private theorem test_gap (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (clock : m * P ≤ π) (coupling : q ^ 2 / (4 * π) ≤ 1 / 137)
    (bound : (∫ z, actionDensity q a ψ z ∂slab P) ≤ m ^ 2 * P)
    {r c v : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hb : 0 ≤ b) (hv₁ : 0 ≤ v)
    (floor : 1 - v ^ 2 ≤ u ^ 2)
    (motion : b + 3 * r / 8 * (3.1416 * u) ≤ c)
    (test : 10887 / 10000 + 2825 / 10000 * u < r * (b + 2 * b ^ 2))
    (read : c ≤ rulerReading ψ 0 (r * m)) :
    |E|/m < v := by
  by_contra! high
  have sq := pow_le_pow_left₀ hv₁ high 2
  rw [div_pow, sq_abs, ← div_pow] at sq
  have s : b + 3 * (r*m) / 8 * (P*u) ≤ c := by
    have t : m * P ≤ 3.1416 := clock.trans Real.pi_lt_d4.le
    linarith only [motion, mul_le_mul_of_nonneg_right t (mul_nonneg hr.le hu)]
  have h := recurrent_uncertainty eq src ha hψ charge hd hp hv ret energy hm
    (mul_pos hr hm) hu hb (by linarith only [floor, sq]) (s.trans read)
  obtain ⟨d, e⟩ := magnetic_constants coupling
  have z := mul_le_mul (add_le_add d (mul_le_mul_of_nonneg_right e hu))
    (sqrt_le_iff.mpr ⟨hm.le, (div_le_iff₀ hp).mpr bound⟩) (sqrt_nonneg _) (by positivity)
  linarith only [h.trans z, mul_lt_mul_of_pos_right test hm]

/-- At least half on the smooth detector, return within π/m, and
the stated coupling and action ceilings give a deficit over 0.25%.
This uses no spatial moments and no lower bound on the coupling. -/
theorem initial_half_cost (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (clock : m * P ≤ π) (coupling : q ^ 2 / (4 * π) ≤ 1 / 137)
    (bound : (∫ z, actionDensity q a ψ z ∂slab P) ≤ m ^ 2 * P)
    (read : 1 / 2 ≤ rulerReading ψ 0 (2 * m)) :
    |E|/m < 1 - 1/400 := by
  exact test_gap eq src ha hψ charge hd hp hv ret energy hm clock coupling bound
    (u := 707/10000) (b := 3334/10000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) read

/-- The initial rms budget implies a lower bound on the soft
reading at inverse length m by a tangent to 1/(1+z). -/
theorem initial_moment_reading (hm : 0 < m) (charge : chargeAt ψ 0 = 1)
    (mi : Integrable (fun x => radius3 x ^ 2 * waveCurrent (profile ψ (0, x)) 0))
    (size : (∫ x, radius3 x ^ 2 * waveCurrent (profile ψ (0, x)) 0) ≤ 1 / (2 * m) ^ 2) :
    4 / 5 ≤ rulerReading ψ 0 m := by
  let ρ (x) := waveCurrent (profile ψ (0, x)) 0
  have n : (∫ x, ρ x) = 1 := (profile_charge ψ 0).trans charge
  have i := Integrable.of_integral_ne_zero (n.trans_ne one_ne_zero)
  have h (x) : 24 * ρ x - 16*m^2 * (radius3 x ^ 2 * ρ x) ≤
      25 * (radialWeight m x * ρ x) := by
    have t : 24 - 16*m^2*radius3 x ^ 2 ≤ 25 * radialWeight m x := by
      unfold radialWeight
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (1 - 4*m^2*radius3 x ^ 2)]
    linarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ ρ x from density_nonneg _)]
  have w := integral_mono ((i.const_mul 24).sub (mi.const_mul (16*m^2)))
    ((weightedCharge_integrable i m).const_mul 25) h
  simp only [Pi.sub_apply] at w
  rw [integral_sub (i.const_mul _) (mi.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, n] at w
  rw [le_div_iff₀ (by positivity)] at size
  change 4/5 ≤ ∫ x, radialWeight m x * ρ x
  linarith only [w, size]

/-- The rms radius is known at the initial instant only. A return
within π/m with the action ceiling forces a deficit over 2.3%. -/
theorem initial_radius_cost (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m)
    (clock : m * P ≤ π) (coupling : q ^ 2 / (4 * π) ≤ 1 / 137)
    (bound : (∫ z, actionDensity q a ψ z ∂slab P) ≤ m ^ 2 * P)
    (mi : Integrable (fun x => radius3 x ^ 2 * waveCurrent (profile ψ (0, x)) 0))
    (size : (∫ x, radius3 x ^ 2 * waveCurrent (profile ψ (0, x)) 0) ≤ 1 / (2 * m) ^ 2) :
    |E|/m < 1 - 23/1000 := by
  have r := initial_moment_reading hm (charge 0) mi size
  rw [← one_mul m] at r
  exact test_gap eq src ha hψ charge hd hp hv ret energy hm clock coupling bound
    (u := 2133/10000) (b := 5487/10000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) r

end Zitter.SelfField
