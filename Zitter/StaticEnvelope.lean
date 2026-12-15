/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RadialMeanTest
import Zitter.SpatialMean

/-!
# A global upper bound with an integrable, nonnegative Laplacian

The average over a scaled bump at a point increases from its
central value. At the origin its growth is at most a constant
times r⁻² for r ≥ 1, using the finite total source in three
dimensions. One larger bump then bounds an arbitrary center.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g χ φ : Space → ℝ} {i j : Fin 3} {x : Space} {r : ℝ}

private theorem radial_lower
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hf : ContDiff ℝ 2 f) (grad : ∀ y i, pd φ i y = y i * χ y)
    (neg : ∀ y, φ y ≤ 0) (pos : ∀ y, 0 ≤ spatialLaplacian f y)
    (x : Space) (hr : 0 ≤ r) :
    (∫ y, χ y) * f x ≤ ∫ y, χ y * f (x + r • y) := by
  have t := (radial_difference hχ hc hφ hφc hf grad x 0 r).2
  simp only [zero_smul,add_zero,integral_mul_const] at t
  rw [← sub_nonneg,t]
  apply intervalIntegral.integral_nonneg hr
  intro u hu
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hu.1)
    (integral_nonpos fun y => mul_nonpos_of_nonpos_of_nonneg (neg y) (pos _))

private theorem radial_source_bound (h : Continuous φ) (hc : HasCompactSupport φ)
    (hg : Continuous g) (ig : Integrable g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → -r * (∫ y, φ y * g (r • y)) ≤ C / r ^ 2 := by
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuous h
  refine ⟨|b| * ∫ x, |g x|,mul_nonneg (abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _),fun r hr => ?_⟩
  have c := hg.comp (continuous_const_smul r)
  have z : (∫ y, |φ y * g (r • y)|) ≤ ∫ y, |b| * |g (r • y)| := by
    apply integral_mono (((h.mul c).integrable_of_hasCompactSupport hc.mul_right).abs)
      ((ig.abs.comp_smul hr.ne').const_mul _)
    intro y
    change |φ y * g (r • y)| ≤ |b| * |g (r • y)|
    rw [abs_mul,← Real.norm_eq_abs (φ y)]
    exact mul_le_mul_of_nonneg_right ((hb y).trans (le_abs_self _)) (abs_nonneg _)
  have t := mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans z) hr.le
  have e := Measure.integral_comp_smul_of_nonneg volume (fun y => |g y|) r (hR := hr.le)
  rw [show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul] at e
  rw [integral_const_mul,e] at t
  rw [neg_mul,← mul_neg]
  refine (mul_le_mul_of_nonneg_left (neg_le_abs _) hr.le).trans (t.trans_eq ?_)
  field_simp

private theorem radial_origin_upper
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hf : ContDiff ℝ 2 f) (grad : ∀ y i, pd φ i y = y i * χ y)
    (ig : Integrable (spatialLaplacian f)) :
    ∃ B : ℝ, ∀ r : ℝ, 1 ≤ r → (∫ y, χ y * f (r • y)) ≤ B := by
  obtain ⟨C,hC,u⟩ := radial_source_bound hφ.continuous hφc (laplacian_continuous hf) ig
  refine ⟨(∫ y, χ y * f y) + C, fun r hr => ?_⟩
  obtain ⟨i,e⟩ := radial_difference hχ hc hφ hφc hf grad 0 1 r
  simp only [zero_add,one_smul] at i e
  have p {t : ℝ} (ht : t ∈ Icc 1 r) : 0 < t := one_pos.trans_le ht.1
  have c : ContinuousOn (fun t => C / t ^ 2) (uIcc 1 r) := by
    rw [uIcc_of_le hr]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (p ht).ne'
  have h := intervalIntegral.integral_mono_on hr i c.intervalIntegrable
    (fun t ht => u t (p ht))
  have t : (∫ t in (1:ℝ)..r, C / t ^ 2) = -C / r - -C / 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -C / t) _
      c.intervalIntegrable
    intro x hx
    rw [uIcc_of_le hr] at hx
    convert (hasDerivAt_const x (-C)).div (hasDerivAt_id' x) (p hx).ne' using 1
    ring
  rw [t,neg_div,div_one] at h
  linarith [div_nonneg hC (zero_le_one.trans hr)]


private theorem compare_radial_centers (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (pos : ∀ y, 0 ≤ χ y) (small : ∀ y, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (out : ∀ y, 2 < ‖y‖ → χ y = 0) (le : ∀ y, χ y ≤ 1)
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hr : 0 < r) (hx : ‖x‖ ≤ r) :
    (∫ y, χ y * f (x + r • y)) ≤ 216 * ∫ y, χ y * f ((6*r) • y) := by
  let z := r⁻¹ • x
  have hz : ‖z‖ ≤ 1 := by
    rw [show z = r⁻¹ • x from rfl,norm_smul,norm_inv,Real.norm_of_nonneg hr.le]
    exact (inv_mul_le_iff₀ hr).mpr (by simpa using hx)
  let G (y : Space) := χ y * f ((6*r) • y)
  have gi : Integrable G :=
    (hχ.mul (hf.comp (continuous_const_smul _))).integrable_of_hasCompactSupport
      hc.mul_right
  have w : (∫ y, G ((1/6:ℝ) • (z+y))) = 216 * ∫ y, G y := by
    rw [integral_add_left_eq_self (fun v => G ((1/6:ℝ) • v)) z,
      Measure.integral_comp_smul_of_nonneg volume G _ (hR := by norm_num),
      show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul]
    norm_num
  change _ ≤ 216 * ∫ y, G y
  rw [← w]
  have v : Continuous (fun y : Space => x + r • y) := by fun_prop
  refine integral_mono ((hχ.mul (hf.comp v)).integrable_of_hasCompactSupport hc.mul_right)
    ((gi.comp_smul (by norm_num : (1/6:ℝ) ≠ 0)).comp_add_left z) ?_
  intro y
  change χ y * f (x + r • y) ≤ G ((1/6:ℝ) • (z+y))
  have a : (6*r) • ((1/6:ℝ) • (z+y)) = x + r • y := by
    rw [smul_smul,show 6*r*(1/6) = r by ring,smul_add,
      show z = r⁻¹ • x from rfl,smul_inv_smul₀ hr.ne']
  unfold G
  rw [a]
  apply mul_le_mul_of_nonneg_right _ (hp _)
  rcases le_or_gt ‖y‖ 2 with hy|hy
  · rw [small ((1/6:ℝ) • (z+y)) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/6)]
      linarith [norm_add_le z y])]
    exact le y
  rw [out _ hy]
  exact pos _

/-- Positive subharmonic functions in three dimensions with finite
total Laplacian are bounded above. No boundary value is supplied. -/
theorem subharmonic_envelope (hf : ContDiff ℝ 2 f) (hp : ∀ x, 0 ≤ f x)
    (ig : Integrable (spatialLaplacian f)) (pos : ∀ y, 0 ≤ spatialLaplacian f y) :
    ∃ B, ∀ y, |f y| ≤ B := by
  obtain ⟨χ,φ,hχ,hc,hφ,hφc,grad,p,small,out,le,neg⟩ := radial_mean_tests
  have w : 0 < ∫ y, χ y := integral_pos_of_integrable_nonneg_ne_zero hχ.continuous
    (hχ.continuous.integrable_of_hasCompactSupport hc) p (x := 0)
    (by rw [small 0 (by simp)]; norm_num)
  obtain ⟨B,hB⟩ := radial_origin_upper hχ hc hφ hφc hf grad ig
  refine ⟨216 * B / (∫ y, χ y),fun x => ?_⟩
  let r := ‖x‖ + 1
  have a : ‖x‖ ≤ r := le_add_of_nonneg_right zero_le_one
  have b : 0 < r := by unfold r; positivity
  rw [abs_of_nonneg (hp x), le_div_iff₀ w, mul_comm]
  exact (radial_lower hχ hc hφ hφc hf grad neg pos x b.le).trans
    ((compare_radial_centers hχ.continuous hc p small out le hf.continuous hp b a).trans
      (mul_le_mul_of_nonneg_left (hB (6*r) (by unfold r; linarith [norm_nonneg x])) (by norm_num)))

end Zitter.SelfField
