/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TiltPotential
import Zitter.HopfBend

/-!
# Finite field energy in the inverse family

Changing the ratio r and the potential coefficient d can keep the
static column on shell at mass (r²−1)d. When rd ≠ 0 the field has
a transverse part that costs infinite energy in physical volume.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {r d t : ℝ}

theorem tilt_electric (hq : q ≠ 0) (r d : ℝ) (x : Spacetime) (i : Fin 4) :
    strength (tiltPotential q r d) i 0 x = 0 := by
  have h := (tiltPotential_smooth hq r d).differentiable (by decide)
  have e (s : ℝ) : tiltPotential q r d (x + s • basis 0) = tiltPotential q r d x := by
    simp [tiltPotential, tiltVector, hopfUnit, lossPotential, lossDen, lossAxis, basis]
  have a : firstD (tiltPotential q r d) 0 x = 0 := by
    apply (first_line h x 0).unique
    simp_rw [e]
    exact hasDerivAt_const _ _
  have b : firstD (tiltPotential q r d) i x 0 = 0 := by
    apply (hasDerivAt_pi.mp (first_line h x i) 0).unique
    simp only [tiltPotential, tiltVector_zero, Pi.add_apply, Pi.smul_apply,
      lossPotential, lossAxis, Matrix.cons_val_zero, smul_zero]
    exact hasDerivAt_const _ _
  simp [strength, a, b]

theorem tilt_external (hq : q ≠ 0) (r d : ℝ) :
    ¬ MaxwellSource q (tiltPotential q r d) (tiltWave r) := by
  intro src
  have f := gauss_slice src (tiltPotential_smooth hq r d) 0 0
  have z (i : Fin 3) : pd (fun _ => 0) i 0 = 0 := by simp [pd]
  simp only [tilt_electric hq, z, Finset.sum_const_zero] at f
  exact mul_ne_zero hq (tiltWave_pos _ _).ne' (neg_eq_zero.mp f.symm)

private theorem tilt_partial (hq : q ≠ 0) (r d : ℝ) (x : Spacetime) (i : Fin 3) :
    firstD (tiltPotential q r d) i.succ x =
      (-(2*r*d/3 * (2*x i.succ))) • lossPotential q x +
        (1 - 2*r*d/3 * lossDen x) • firstD (lossPotential q) i.succ x := by
  apply (first_line ((tiltPotential_smooth hq r d).differentiable (by decide)) x i.succ).unique
  simp_rw [tiltPotential_form hq r d]
  have e := ((((lossDen_line x i).const_mul (2*r*d/3)).const_sub 1).smul
    (first_line ((lossPotential_smooth hq).differentiable (by decide)) x i.succ)).const_add
    ((d/q*(1+r^2)) • basis 0)
  rw [add_comm (-(2*r*d/3 * (2*x i.succ)) • lossPotential q x)]
  simpa only [zero_smul, add_zero] using! e

private theorem tilt_component (hq : q ≠ 0) (r d : ℝ) (x : Spacetime)
    (i j k : Fin 3) (h : strength (lossPotential q) i.succ j.succ x =
      -(12 * lossAxis x k.succ) / (q * lossDen x ^ 3)) :
    q * strength (tiltPotential q r d) i.succ j.succ x =
      (-12 / lossDen x ^ 2 + 8*r*d / lossDen x) * hopfUnit x k.succ +
        4*r*d / lossDen x *
          (x i.succ * hopfUnit x j.succ - x j.succ * hopfUnit x i.succ) := by
  have signs (l : Fin 3) : η l.succ = -1 := by fin_cases l <;> rfl
  have e : strength (tiltPotential q r d) i.succ j.succ x =
      (1 - 2*r*d/3 * lossDen x) * strength (lossPotential q) i.succ j.succ x +
        4*r*d/3 * (x i.succ * lossPotential q x j.succ - x j.succ * lossPotential q x i.succ) := by
    rw [strength, strength, tilt_partial hq, tilt_partial hq]
    simp only [signs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have p := lossDen_pos x
  rw [e, h]
  simp only [lossPotential, hopfUnit, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem magnetic_square (x : Spacetime) (a b : ℝ) :
    let n := hopfUnit x
    (a*n 3 + b*(x 1*n 2 - x 2*n 1))^2 + (a*n 1 + b*(x 2*n 3 - x 3*n 2))^2 +
      (a*n 2 + b*(x 3*n 1 - x 1*n 3))^2 = a^2 + b^2 * (x 1^2 + x 2^2) := by
  intro n
  have e := hopfUnit_length x
  have f := hopfUnit_dot x
  simp only [Fin.sum_univ_three, Fin.reduceSucc] at e f
  linear_combination (a^2 + b^2*(x 1^2 + x 2^2 + x 3^2)) * e -
    b^2 * (n 1*x 1 + n 2*x 2 + n 3*x 3 + x 3) * f

/-- Exact field energy density. The second square is the
contribution transverse to the original magnetic direction. -/
theorem tilt_energy_density (hq : q ≠ 0) (r d : ℝ) (x : Spacetime) :
    2 * q ^ 2 * radiationStress (tiltPotential q r d) 0 0 x =
      (-12 / lossDen x ^ 2 + 8*r*d / lossDen x)^2 +
        (4*r*d / lossDen x)^2 * (x 1^2 + x 2^2) := by
  obtain ⟨u,v,w⟩ := loss_magnetic hq x
  have e := tilt_component hq r d x 1 2 0 u
  have f := tilt_component hq r d x 2 0 1 v
  have g := tilt_component hq r d x 0 1 2 w
  simp only [Fin.reduceSucc] at e f g
  rw [mul_comm 2, mul_assoc, radiation_energy]
  simp only [tilt_electric hq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, mul_add (q ^ 2), ← mul_pow q, e, f, g]
  exact magnetic_square x _ _

private theorem slow_tail {f : Space → ℝ} (cf : Continuous f) (nn : ∀ y, 0 ≤ f y)
    (h : ∀ y, f y ≤ 4 * f ((2 : ℝ) • y)) (nz : ∃ y, f y ≠ 0) :
    ¬ Integrable f := by
  intro hf
  have g : Integrable (fun y => f ((2 : ℝ) • y)) :=
    (integrable_comp_smul_iff volume f (two_ne_zero (α := ℝ))).mpr hf
  have a := integral_mono hf (g.const_mul 4) h
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f 2
      (hR := by norm_num), Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at a
  have b : (∫ y, f y) = 0 := le_antisymm (by linarith) (integral_nonneg nn)
  have zero := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg nn hf).mp b) cf continuous_zero
  obtain ⟨z,hz⟩ := nz
  exact hz (congrFun zero z)

private theorem transverse_zero (hq : q ≠ 0)
    (h : Integrable (fun y => radiationStress (tiltPotential q r d) 0 0 (slice t y))) :
    r * d = 0 := by
  by_contra nz
  let f : Space → ℝ := fun y => (4*r*d / lossDen (slice t y))^2 * (y 0^2 + y 1^2)
  have cf : Continuous f :=
    ((continuous_const.div (lossDen_smooth.continuous.comp (smooth_slice t).continuous)
      (fun y => (lossDen_pos _).ne')).pow 2).mul
        (show Continuous (fun y : Space => y 0^2 + y 1^2) by fun_prop)
  have nn (y : Space) : 0 ≤ f y := by unfold f; positivity
  have hi : Integrable f := by
    apply (h.const_mul (2*q^2)).mono' cf.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (nn y), tilt_energy_density hq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have bound (y : Space) : f y ≤ 4 * f ((2 : ℝ) • y) := by
    have u := lossDen_pos (slice t y)
    have v := lossDen_pos (slice t ((2 : ℝ) • y))
    have e : lossDen (slice t ((2 : ℝ) • y)) ≤ 4 * lossDen (slice t y) := by
      simp only [lossDen, slice, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
      linarith
    have z := pow_le_pow_left₀ v.le e 2
    unfold f
    simp only [Pi.smul_apply, smul_eq_mul, div_pow]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left z
      (show 0 ≤ (4*r*d)^2 * (y 0^2 + y 1^2) by positivity)]
  apply slow_tail cf nn bound _ hi
  refine ⟨![1,0,0], ?_⟩
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one]
  exact pow_ne_zero _ (div_ne_zero (by rw [mul_assoc]; exact mul_ne_zero (by norm_num) nz)
    (lossDen_pos _).ne')

/-- The field has finite energy on one (equivalently every) slice
exactly when the shift changes no spatial component. -/
theorem tilt_finite_energy_iff (hq : q ≠ 0) (r d t : ℝ) :
    Integrable (fun y => radiationStress (tiltPotential q r d) 0 0 (slice t y)) ↔
      r * d = 0 := by
  refine ⟨transverse_zero hq, fun e => ?_⟩
  have h : radiationStress (tiltPotential q r d) 0 0 = radiationStress (lossPotential q) 0 0 := by
    funext x
    apply mul_left_cancel₀ (show 2*q^2 ≠ 0 by positivity)
    rw [tilt_energy_density hq, loss_radiation hq, mul_assoc 8, mul_assoc 4, e]
    have z := lossDen_pos x
    field_simp
    ring
  rw [h]
  apply Integrable.of_integral_ne_zero
  rw [loss_energy hq]
  positivity

/-- For nonzero lower to upper ratio a finite-energy prescribed
field forces m = 0. The upper sector alone is the sharp exception. -/
theorem finite_tilt_mass (hq : q ≠ 0) (hr : r ≠ 0)
    (eq : DiracMatrixA m 1 q a (tiltWave r))
    (h : Integrable (fun y => radiationStress a 0 0 (slice t y))) : m = 0 := by
  by_cases k : r ^ 2 = 1
  · obtain ⟨d, _, e⟩ := (tiltWave_inverse hq).mp eq 0
    rw [e, k, sub_self, zero_mul]
  rw [(tiltPotential_iff hq k).mp eq, tilt_finite_energy_iff hq] at h
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hr)).resolve_right
    (sub_ne_zero.mpr k)

end Zitter.SelfField
