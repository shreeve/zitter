/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VertexRadial

/-!
# A static magnetic moment and a spacelike exchange

For a vector coupled to a conserved current write s = M²/m². Normalize its
one-loop magnetic moment to the massless result with the same coupling.
At positive dimensionless spacelike momentum c = Q²/m², the exchange ratio
relative to a massless propagator is c/(c+s). Both weights are per unit
squared coupling. We compare them first for one mass.
-/

noncomputable section
namespace Zitter.VectorMoment
open Set Real MeasureTheory Filter Topology

variable {s z r : ℝ}

/-- The normalized one-loop vector contribution at mass ratio squared s. -/
def moment (s : ℝ) : ℝ :=
  ∫ r : ℝ in Ioo 0 1, 2*r^2*(1-r) / (r^2 + s*(1-r))

/-- Spacelike exchange divided by the same exchange at zero vector mass.
This is the one-propagator response, before any squaring of an amplitude. -/
def exchange (c s : ℝ) := c / (c + s)

/-- The two limiting shapes have denominators A and B. Their convex
combination uses z = s/(s + 2/3). -/
def mixDen (z r : ℝ) := (1-z)*r^2 + z*(2/3)*(1-r)

def density (z r : ℝ) := 2*r^2*(1-r) / mixDen z r

/-- Ratio of the moment to exchange at c = 2/3, including the endpoint at infinity. -/
def ratio (z : ℝ) := ∫ r : ℝ in Ioo 0 1, density z r

theorem mix_pos (hz : z ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < mixDen z r := by
  have a := sub_pos.mpr hr.2
  have b := hr.1
  unfold mixDen
  rcases hz.1.eq_or_lt with e|e
  · subst z; norm_num; positivity
  · have d := sub_nonneg.mpr hz.2
    positivity

theorem density_nonneg (hz : z ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 ≤ density z r :=
  div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr.2.le)) (mix_pos hz hr).le

/-- Convexity of the reciprocal gives a pointwise chord between the
massless and heavy limits. The exact slack is a square. -/
theorem density_chord (hz : z ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    density z r ≤ (1-z)*(2*(1-r)) + z*(3*r^2) := by
  rw [density, div_le_iff₀ (mix_pos hz hr)]
  have h := mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))
    (sq_nonneg (3*r^2 - 2*(1-r)))
  unfold mixDen
  linarith

private lemma bound (hz : z ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) 1), ‖density z r‖ ≤ 3 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg hz hr)]
  apply (density_chord hz hr).trans
  have a : 2*(1-r) ≤ 3 := by linarith [hr.1]
  have b : 3*r^2 ≤ 3 := by nlinarith [hr.1, hr.2]
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hz.2), mul_le_mul_of_nonneg_left b hz.1]

private lemma density_meas (z : ℝ) : Measurable (density z) := by
  unfold density mixDen
  fun_prop

theorem density_integrable (hz : z ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (density z) (Ioo 0 1) :=
  (integrableOn_const (s := Ioo (0:ℝ) 1) (C := (3:ℝ)) (by simp)).mono'
    (density_meas z).aestronglyMeasurable (bound hz)

/-- The two isolated endpoint singularities have no effect on continuity. -/
theorem ratio_continuous : ContinuousOn ratio (Icc 0 1) := by
  refine continuousOn_of_dominated (F := density) (bound := fun _ => 3)
    (fun u _ => (density_meas u).aestronglyMeasurable) (fun _ hz => bound hz)
    (integrableOn_const (by simp)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact continuousOn_const.div (show ContinuousOn (fun u => mixDen u r) (Icc 0 1) by
    unfold mixDen; fun_prop) (fun _ hz => (mix_pos hz hr).ne')

theorem density_zero (hr : r ∈ Ioo (0 : ℝ) 1) : density 0 r = 2*(1-r) := by
  have nr := hr.1
  simp only [density, mixDen, sub_zero, one_mul, zero_mul, add_zero]
  field_simp

theorem density_one (hr : r ∈ Ioo (0 : ℝ) 1) : density 1 r = 3*r^2 := by
  have nr := sub_pos.mpr hr.2
  simp only [density, mixDen, sub_self, zero_mul, one_mul, zero_add]
  field_simp

private lemma moment_endpoints :
    (∫ r : ℝ in Ioo 0 1, 2*(1-r)) = 1 ∧ (∫ r : ℝ in Ioo 0 1, 3*r^2) = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  constructor
  · have d (r : ℝ) : HasDerivAt (fun x => 2*x - x^2) (2*(1-r)) r := by
      have h := hasDerivAt_id' r
      apply ((h.const_mul 2).sub (h.fun_pow 2)).congr_deriv
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
      ((by fun_prop : Continuous (fun r : ℝ => 2*(1-r))).intervalIntegrable _ _)]
    norm_num
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num

theorem ratio_zero : ratio 0 = 1 :=
  (setIntegral_congr_fun measurableSet_Ioo (fun _ hr => density_zero hr)).trans moment_endpoints.1

theorem ratio_one : ratio 1 = 1 :=
  (setIntegral_congr_fun measurableSet_Ioo (fun _ hr => density_one hr)).trans moment_endpoints.2

theorem ratio_le_one (hz : z ∈ Icc (0 : ℝ) 1) : ratio z ≤ 1 := by
  have a := (density_integrable (z := 0) (by simp)).const_mul (1-z)
  have b := (density_integrable (z := 1) (by simp)).const_mul z
  have e : ratio z ≤ ∫ r : ℝ in Ioo 0 1, (1-z)*density 0 r + z*density 1 r := by
    apply integral_mono_ae (density_integrable hz) (a.add b)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simpa only [Pi.add_apply, density_zero hr, density_one hr] using density_chord hz hr
  rw [integral_add a b, integral_const_mul, integral_const_mul, ← ratio, ← ratio,
    ratio_zero, ratio_one] at e
  linarith

/-- Compact coordinate for the nonnegative squared mass ratio. -/
def mix (s : ℝ) := s / (2/3+s)

theorem mix_range (hs : 0 ≤ s) : mix s ∈ Ico (0:ℝ) 1 := by
  unfold mix
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem mix_limit : Tendsto mix atTop (𝓝 1) := by
  have t : Tendsto (fun s : ℝ => 2/3 + s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have b := ((tendsto_const_nhds (x := (2/3 : ℝ))).div_atTop t).const_sub 1
  rw [sub_zero] at b
  refine b.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  unfold mix
  field_simp
  ring

theorem exchange_pos {c : ℝ} (hc : 0 < c) (hs : 0 ≤ s) : 0 < exchange c s :=
  div_pos hc (add_pos_of_pos_of_nonneg hc hs)

theorem moment_integrand (hs : 0 ≤ s) (r : ℝ) :
    2*r^2*(1-r) / (r^2 + s*(1-r)) = exchange (2/3) s * density (mix s) r := by
  have fac : mixDen (mix s) r = exchange (2/3) s * (r^2 + s*(1-r)) := by
    unfold mixDen mix exchange
    have h : 0 < (2:ℝ)/3 + s := by positivity
    field_simp
    ring
  have e := (exchange_pos (c := 2/3) (by norm_num) hs).ne'
  rw [density, fac, ← mul_div_assoc, mul_div_mul_left _ _ e]

theorem moment_factor (hs : 0 ≤ s) :
    moment s = exchange (2/3) s * ratio (mix s) := by
  unfold ratio moment
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun r _ => moment_integrand hs r)

theorem moment_zero : moment 0 = 1 := by
  rw [moment_factor le_rfl, show mix 0 = 0 by simp [mix], ratio_zero]
  norm_num [exchange]

theorem moment_continuous : ContinuousOn moment (Ici 0) := by
  have h : ContinuousOn mix (Ici 0) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id) fun _ hs =>
      (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 2/3) hs).ne'
  have he : ContinuousOn (exchange (2/3)) (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun _ hs =>
      (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 2/3) hs).ne'
  exact (he.mul (ratio_continuous.comp h (fun _ hs => Ico_subset_Icc_self (mix_range hs)))).congr
    (fun _ hs => moment_factor hs)

theorem ratio_heavy : Tendsto (fun s => ratio (mix s)) atTop (𝓝 1) := by
  have t : Tendsto mix atTop (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨mix_limit, ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs using Ico_subset_Icc_self (mix_range hs)
  have h := (ratio_continuous 1 (by simp)).tendsto.comp t
  rwa [ratio_one] at h

end Zitter.VectorMoment
