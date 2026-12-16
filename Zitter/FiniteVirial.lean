/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Recurrent

/-!
# Quantitative virial estimate without exact recurrence

A cutoff controls the endpoint momentum contribution. Outside a cube
we retain a tail integral, so the estimate applies to Coulomb fields
without finite stress moments. On Space the norm is the maximum norm.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Real Filter

/-- Sum of the L¹ changes of the three total momentum densities. -/
def momentumChange (T : Tensor) (P : ℝ) : ℝ :=
  ∑ k : Fin 3, ∫ x, |T 0 k.succ P x - T 0 k.succ 0 x|

/-- Space-time integral of the absolute diagonal stresses. -/
def diagonalSize (T : Tensor) (P : ℝ) : ℝ :=
  ∑ k : Fin 3, ∫ z, |T k.succ k.succ z.1 z.2| ∂slab P

/-- The part outside the cube of half-width d centred at the origin. -/
def outerStress (T : Tensor) (P d : ℝ) : ℝ :=
  ∑ k : Fin 3, ∫ z in {z : ℝ × Space | d < ‖z.2‖}, |T k.succ k.succ z.1 z.2| ∂slab P

private theorem window_error (x : ℝ) :
    |1 - cos x| ≤ x^2/2 ∧ |1 - cos x| ≤ 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one x))]
  have s := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := x/2)) 2
  rw [sq_abs, sq_abs] at s
  have e := cos_two_mul' (x/2)
  rw [show 2 * (x/2) = x by ring] at e
  exact ⟨by linarith [sin_sq_add_cos_sq (x/2)], by linarith [neg_one_le_cos x]⟩

variable {P R δ : ℝ} {T : Tensor}

private theorem window_tail (f : ℝ × Space → ℝ) (hi : Integrable f (slab P))
    (k : Fin 3) (hr : 0 < R) :
    |(∫ z, f z ∂slab P) - ∫ z, cos (R⁻¹ * z.2 k) * f z ∂slab P| ≤
      δ^2/2 * (∫ z, |f z| ∂slab P) +
        2 * ∫ z in {z : ℝ × Space | δ*R < ‖z.2‖}, |f z| ∂slab P := by
  let g (z : ℝ × Space) := cos (R⁻¹ * z.2 k) * f z
  have hg : Integrable g (slab P) := hi.bdd_mul
    (show Continuous (fun z : ℝ × Space => cos (R⁻¹ * z.2 k)) by fun_prop).aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun _ => abs_cos_le_one _)
  let S := {z : ℝ × Space | δ*R < ‖z.2‖}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const measurable_snd.norm
  have tail : Integrable (S.indicator fun z => |f z|) (slab P) := hi.abs.indicator hS
  have point (z : ℝ × Space) :
      |f z - g z| ≤ δ^2/2 * |f z| + 2 * S.indicator (fun y => |f y|) z := by
    have e : f z - g z = (1 - cos (R⁻¹ * z.2 k)) * f z := by unfold g; ring
    rw [e, abs_mul]
    by_cases h : z ∈ S
    · rw [indicator_of_mem h]
      exact (mul_le_mul_of_nonneg_right (window_error _).2 (abs_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
    · have hn : ‖z.2‖ ≤ δ * R := le_of_not_gt h
      have h₁ : |z.2 k| ≤ δ * R := (norm_le_pi_norm z.2 k).trans hn
      have h₂ : |R⁻¹ * z.2 k| ≤ δ := by
        rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_eq_div]
        exact (div_le_iff₀ hr).mpr h₁
      have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
      rw [sq_abs] at h₃
      rw [indicator_of_notMem h, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right ((window_error _).1.trans (by linarith)) (abs_nonneg _)
  have bound := integral_mono (hi.sub hg).abs ((hi.abs.const_mul (δ^2/2)).add (tail.const_mul 2))
    (show _ ≤ _ from fun z => point z)
  simp only [Pi.add_apply, Pi.sub_apply, integral_add (hi.abs.const_mul (δ^2/2))
    (tail.const_mul 2), integral_const_mul, integral_indicator hS] at bound
  rw [← integral_sub hi hg]
  exact abs_integral_le_integral_abs.trans bound

private theorem window_endpoints (f g : Space → ℝ) (hf : Integrable f) (hg : Integrable g)
    (k : Fin 3) (hr : 0 < R) :
    |(∫ x, R * sin (R⁻¹ * x k) * f x) - ∫ x, R * sin (R⁻¹ * x k) * g x| ≤
      R * ∫ x, |f x - g x| := by
  let u (x : Space) := R * sin (R⁻¹ * x k)
  have hu : Continuous u := by unfold u; fun_prop
  have hb (x) : ‖u x‖ ≤ R := by
    unfold u
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_sin_le_one _)
  have l := hf.bdd_mul hu.aestronglyMeasurable (Eventually.of_forall hb)
  have r := hg.bdd_mul hu.aestronglyMeasurable (Eventually.of_forall hb)
  rw [← integral_sub l r, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (l.sub r).abs
    ((hf.sub hg).abs.const_mul R) (fun x => ?_))
  simp only [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)

/-- A finite-time trace bound. P is the elapsed time, R the scale of
the bounded sine window and δR the half-width of the stress measurement.
This estimate uses no return, time average limit or positivity of T. -/
theorem finite_trace (hd : ∀ μ ν, Decaying (T μ ν)) (hc : Conserved T)
    (hp : 0 < P) (hr : 0 < R) (δ : ℝ)
    {s : ℝ × Space → ℝ} (tr : ∀ t x, T 0 0 t x -
      ∑ k : Fin 3, T k.succ k.succ t x = s (t, x)) :
    |P * (∫ x, T 0 0 0 x) - ∫ z, s z ∂slab P| ≤
      R * momentumChange T P + δ^2/2 * diagonalSize T P + 2 * outerStress T P (δ*R) := by
  let G (k : Fin 3) (z : ℝ × Space) := T k.succ k.succ z.1 z.2
  have hi (k) : Integrable (G k) (slab P) := (hd _ _).bulk P hp.le
  have e : s = fun z => T 0 0 z.1 z.2 - ∑ k, G k z :=
    funext fun z => (tr z.1 z.2).symm
  have he := slab_constant hp.le ((hd 0 0).bulk P hp.le) (fun _ => decaying_energy hd hc)
  rw [e, integral_sub ((hd 0 0).bulk P hp.le) (integrable_finsetSum _ (fun k _ => hi k)),
    he, sub_sub_cancel, integral_finsetSum _ (fun k _ => hi k)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold momentumChange diagonalSize outerStress
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have a := window_tail (G k) (hi k) k hr (δ := δ)
  have b := window_endpoints _ _ ((hd 0 k.succ).space P) ((hd 0 k.succ).space 0) k hr
  have w := sine_window hd hc hp.le k k.succ hr
  rw [← w] at b
  let B := ∫ z, cos (R⁻¹ * z.2 k) * G k z ∂slab P
  have c := abs_add_le ((∫ z, G k z ∂slab P) - B) B
  rw [sub_add_cancel] at c
  exact c.trans ((add_le_add a b).trans_eq (by unfold G; ring))

/-- A sustained mismatch forces stress to large distances. Under
uniform budgets B for the momentum change and KP for the stress,
a gap of ε requires at least εP/4 outside a cube growing linearly in P. -/
theorem stress_escape (hd : ∀ μ ν, Decaying (T μ ν)) (hc : Conserved T)
    (hp : 0 < P) {B K ε : ℝ} (hb : 0 < B) (hk : 0 < K) (hε : 0 < ε)
    (change : momentumChange T P ≤ B) (size : diagonalSize T P ≤ K * P)
    {s : ℝ × Space → ℝ} (tr : ∀ t x, T 0 0 t x -
      ∑ k : Fin 3, T k.succ k.succ t x = s (t, x))
    (gap : ε * P ≤ |P * (∫ x, T 0 0 0 x) - ∫ z, s z ∂slab P|) :
    ε * P / 4 ≤ outerStress T P (√(ε/(2*K)) * (ε*P/(4*B))) := by
  have hr : 0 < ε*P/(4*B) := by positivity
  have w := gap.trans (finite_trace hd hc hp hr (√(ε/(2*K))) tr)
  rw [Real.sq_sqrt (by positivity)] at w
  have e : ε*P/(4*B) * momentumChange T P ≤ ε*P/4 := by
    refine (mul_le_mul_of_nonneg_left change hr.le).trans_eq ?_
    field_simp
  have a : ε/(2*K)/2 * diagonalSize T P ≤ ε*P/4 := by
    refine (mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ ε/(2*K)/2)).trans_eq ?_
    field_simp
    norm_num
  linarith

end Zitter.SelfField
