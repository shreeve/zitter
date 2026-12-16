/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.EuclideanAverage

/-!
# Euclidean four-ball normalization of the vertex

Compute the four-dimensional volume and the radial integral up to radius R.
In particular the factor π² in the infinite-radius expression is derived.
-/

noncomputable section
namespace Zitter.Vertex
open MeasureTheory Real Metric Set Filter Topology

variable {R d : ℝ}

private theorem unit_volume :
    volume.real (ball (0 : FourSpace) 1) = π^2/2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin]
  have e : Gamma ((↑(4 : ℕ) : ℝ)/2 + 1) = 2 := by
    rw [show (↑(4 : ℕ) : ℝ)/2 = ↑(2 : ℕ) by norm_num, Gamma_nat_eq_factorial]
    norm_num
  rw [e, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [show (4 : ℕ) = 2*2 by norm_num, pow_mul, sq_sqrt pi_pos.le]

theorem radial_four (hR : 0 ≤ R) (f : ℝ → ℝ) :
    (∫ l in ball (0 : FourSpace) R, f ‖l‖) =
      2*π^2 * ∫ t : ℝ in 0..R, t^3 * f t := by
  have e : (ball (0 : FourSpace) R).indicator (fun l => f ‖l‖) =
      fun l => (Iio R).indicator f ‖l‖ := by
    ext l
    simp [indicator, Metric.mem_ball]
  rw [← integral_indicator measurableSet_ball, e, integral_fun_norm_addHaar volume
    ((Iio R).indicator f), unit_volume, finrank_euclideanSpace, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul]
  have h (t : ℝ) : t ^ ((4 : ℕ)-1) • (Iio R).indicator f t =
      (Iio R).indicator (fun u => u^3*f u) t := by rw [indicator_mul_right]; rfl
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, intervalIntegral.integral_of_le hR,
    integral_Ioc_eq_integral_Ioo]
  push_cast
  ring

/-- Fraction of the magnetic radial integral retained by a four-ball. -/
def retained (R d : ℝ) := (R^2 / (R^2+d))^2

/-- Exact radial integral at a finite cutoff, including its angular measure. -/
theorem four_ball (hR : 0 ≤ R) (hd : 0 < d) :
    (∫ l in ball (0 : FourSpace) R, 1 / (‖l‖^2+d)^3) =
      π^2 / (2*d) * retained R d := by
  rw [radial_four hR (fun t => 1 / (t^2+d)^3)]
  have e (t : ℝ) : HasDerivAt (fun u => (u^2/(u^2+d))^2/(4*d))
      (t^3 * (1/(t^2+d)^3)) t := by
    have h := (hasDerivAt_id' t).fun_pow 2
    apply (((h.div (h.add_const d) (by positivity)).fun_pow 2).div_const (4*d)).congr_deriv
    simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have c : Continuous (fun t => t^3*(1/(t^2+d)^3)) := by
    fun_prop (disch := intro; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e t)
    (c.intervalIntegrable _ _)]
  simp only [retained, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    zero_div, sub_zero]
  ring

theorem retained_range (R : ℝ) (hd : 0 < d) : retained R d ∈ Icc 0 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))⟩

theorem retained_mono (R : ℝ) {u : ℝ} (hd : 0 < d) (hu : d ≤ u) :
    retained R u ≤ retained R d := by
  exact pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (by linarith [sq_nonneg R]))
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) 2

/-- Simultaneous variation of a bounded denominator offset and a cutoff
going to infinity. -/
theorem retained_limit {ι : Type*} {l : Filter ι} {A D : ι → ℝ} (ha : Tendsto A l atTop)
    (hd : Tendsto D l (𝓝 d)) : Tendsto (fun i => retained (A i) (D i)) l (𝓝 1) := by
  have a : Tendsto (fun i => A i ^ 2) l atTop :=
    (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp ha
  have u : Tendsto (fun i => A i ^ 2 + D i) l atTop := by
    refine tendsto_atTop_mono' l ?_ (tendsto_atTop_add_const_right _ (d-1) a)
    filter_upwards [hd.eventually (lt_mem_nhds (by linarith : d-1 < d))] with i hi
    exact add_le_add le_rfl hi.le
  have e := ((hd.div_atTop u).const_sub 1).pow 2
  rw [sub_zero, one_pow] at e
  refine e.congr' ?_
  filter_upwards [u.eventually (eventually_gt_atTop 0)] with i hi
  unfold retained
  field_simp
  ring

end Zitter.Vertex
