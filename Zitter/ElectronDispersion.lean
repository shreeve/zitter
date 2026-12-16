/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ElectronTwoLoop

/-!
# Agreement of dispersive and Feynman-parameter polarization

For a pair of speed z in its center-of-mass frame, the squared mass ratio
is 4/(1-z²). Integrate its subtracted spacelike exchange in z. The equality
to the logarithmic kernel follows from an even change of variables and one
integration by parts. No continuation to timelike momentum is used.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Real Set MeasureTheory MassScale

variable {x z : ℝ}

/-- Spectral density times the logarithmic Jacobian and spacelike
exchange x/(x+s) in units α/(3π), after canceling 1-z². -/
def response (x z : ℝ) := x*z^2*(3-z^2)/(4+x*(1-z^2))

private def folded (x z : ℝ) := 3*(1-z^2)/2 * log (1+x*(1-z^2)/4)

private theorem pole_ok (hx : 0 ≤ x) (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 < 1+x*(1-z^2)/4 := by
  have b : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
  positivity

private theorem folded_cont (hx : 0 ≤ x) : ContinuousOn (folded x) (Icc (-1) 1) := by
  have h : ContinuousOn (fun z : ℝ => 1+x*(1-z^2)/4) (Icc (-1) 1) := by fun_prop
  exact (show ContinuousOn (fun z : ℝ => 3*(1-z^2)/2) (Icc (-1) 1) by fun_prop).mul
    (h.log fun _ hz => (pole_ok hx hz).ne')

theorem response_cont (hx : 0 ≤ x) : ContinuousOn (response x) (Icc 0 1) := by
  have h : ContinuousOn (fun z : ℝ => 4+x*(1-z^2)) (Icc 0 1) := by fun_prop
  refine (show ContinuousOn (fun z : ℝ => x*z^2*(3-z^2)) (Icc 0 1) by fun_prop).div h ?_
  intro u hu
  have e : 0 ≤ 1-u^2 := by nlinarith [hu.1,hu.2]
  positivity

/-- Change of variables from a signed speed to a unit interval, for even integrands. -/
theorem fold_even (f : ℝ → ℝ) (cf : ContinuousOn f (Icc (-1) 1))
    (even : ∀ u, f (-u) = f u) :
    (∫ v : ℝ in 0..1, f (1-2*v)) = ∫ z : ℝ in 0..1, f z := by
  have l : (∫ u : ℝ in -1..0, f u) = ∫ u : ℝ in 0..1, f u := by
    have t := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
    simp only [even, neg_zero] at t
    exact t.symm
  have i := cf.intervalIntegrable_of_Icc (μ := volume) (by norm_num)
  have j := (cf.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) le_rfl))
    |>.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have a : IntervalIntegrable f volume (-1) 0 := i.trans j.symm
  rw [intervalIntegral.integral_comp_sub_mul _ (by norm_num : (2 : ℝ) ≠ 0),
    show (1 : ℝ)-2*1 = -1 by norm_num, mul_zero, sub_zero,
    ← intervalIntegral.integral_add_adjacent_intervals a j, l, smul_eq_mul]
  ring

private theorem fold (hx : 0 ≤ x) :
    vpLog x = ∫ z : ℝ in 0..1, folded x z := by
  have e (v : ℝ) : 6*vpPair v*log (1+x*vpPair v) = folded x (1-2*v) := by
    unfold folded vpPair
    rw [show 1-(1-2*v)^2 = 4*(v*(1-v)) by ring]
    rw [show x*(4*(v*(1-v)))/4 = x*(v*(1-v)) by ring]
    ring
  unfold vpLog
  simp_rw [e]
  exact fold_even _ (folded_cont hx) (by intro u; simp [folded])

private theorem diff (hx : 0 ≤ x) (hz : z ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => t*(3-t^2)/2 * log (1+x*(1-t^2)/4))
      (folded x z - response x z) z := by
  have nz := pole_ok hx (z := z) ⟨by linarith [hz.1], hz.2⟩
  have p : 0 < 4+x*(1-z^2) := by linarith
  have t := hasDerivAt_id' z
  have s := t.fun_pow 2
  have a := (t.mul ((hasDerivAt_const z (3 : ℝ)).sub s)).div_const 2
  have b := (hasDerivAt_const z (1 : ℝ)).add
    ((((hasDerivAt_const z (1 : ℝ)).sub s).const_mul x).div_const 4)
  refine (a.mul (b.log nz.ne')).congr_deriv ?_
  unfold folded response
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Once-subtracted spacelike polarization in either parameterization. -/
theorem polarization_dispersion (hx : 0 ≤ x) :
    (∫ z : ℝ in Ioo 0 1, response x z) = vpLog x := by
  have i := ((folded_cont hx).mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) le_rfl))
    |>.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have j := (response_cont hx).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => diff hx (z := z) (by rwa [uIcc_of_le zero_le_one] at hz)) (i.sub j)
  rw [intervalIntegral.integral_sub i j] at e
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, fold hx]
  exact (sub_eq_zero.mp (show (∫ z : ℝ in 0..1, folded x z) -
    (∫ z : ℝ in 0..1, response x z) = 0 by simpa using e)).symm

end Zitter.ElectronLoop
