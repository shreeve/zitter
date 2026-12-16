/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalGrowth
import Zitter.EuclideanRadius

/-!
# Absolute convergence with a Pauli-Villars photon

The physics input is one subtracting propagator of the same coupling
and larger squared mass W. The difference gains two powers of momentum
uniformly in ε, including ε = 0. This gain is essential for Fubini.
-/

noncomputable section
namespace Zitter.Causal
open MeasureTheory Vertex Real Metric Filter

variable {n : ℕ} {m t w W : ℝ} {p k : Spacetime}

private theorem cube_diff (A B : ℂ) {d : ℝ} (hd : 0 < d) (ha : d ≤ ‖A‖) (hb : d ≤ ‖B‖) :
    ‖1/A^3 - 1/B^3‖ ≤ ‖B-A‖ * (3/d^4) := by
  have a := norm_pos_iff.mp (hd.trans_le ha)
  have b := norm_pos_iff.mp (hd.trans_le hb)
  have e : 1/A^3 - 1/B^3 = (B-A) * (1/(A^3*B) + 1/(A^2*B^2) + 1/(A*B^3)) := by
    field_simp
    ring
  have f (X Y : ℝ) (hX : d ≤ X) (hY : d ≤ Y) (i j : ℕ) (h : i+j=4) :
      1 / (X^i*Y^j) ≤ 1 / d^4 := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [← h, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hd.le hX _) (pow_le_pow_left₀ hd.le hY _)
      (by positivity) (pow_nonneg (hd.le.trans hX) _)
  rw [e, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_div, norm_one, norm_mul, norm_pow]
  rw [show 3/d^4 = 1/d^4 + 1/d^4 + 1/d^4 by ring]
  simpa only [pow_one] using add_le_add (add_le_add (f _ _ ha hb 3 1 rfl) (f _ _ ha hb 2 2 rfl))
    (f _ _ ha hb 1 3 rfl)

theorem euclid_nonzero {d : ℝ} (hd : 0 < d) (ε : ℝ) (l : FourSpace) :
    euclidDen d ε l ≠ 0 := by
  have : (euclidDen d ε l).re = ‖l‖^2+d := by simp [euclidDen, sq]
  intro h
  rw [h, Complex.zero_re] at this
  exact (show 0 < ‖l‖^2+d by positivity).ne this

private theorem delta_diff (m t : ℝ) (hW : w ≤ W) {u : Param} (hu : u ∈ square)
    (l : FourSpace) (ε : ℝ) :
    ‖euclidDen (delta m t W u) ε l - euclidDen (delta m t w u) ε l‖ ≤ W-w := by
  have e : euclidDen (delta m t W u) ε l - euclidDen (delta m t w u) ε l =
      (((1-u.2)*(W-w) : ℝ) : ℂ) := by
    unfold euclidDen delta offset
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.2)
    (sub_nonneg.mpr hW))]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hW) (sub_le_self _ hu.2.1)

theorem radial_int {d : ℝ} (hd : 0 < d) :
    Integrable (fun l : FourSpace => 1 / (‖l‖^2+d)^3) := by
  have h : Continuous (fun l : FourSpace => 1 / (‖l‖^2+d)^3) := by
    fun_prop (disch := intro; positivity)
  apply (aecover_ball (x := (0 : FourSpace)) (tendsto_id : Tendsto id atTop atTop))
    |>.integrable_of_integral_norm_bounded (π^2/(2*d))
  · intro R
    exact (h.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have e (l : FourSpace) : ‖1 / (‖l‖^2+d)^3‖ = 1 / (‖l‖^2+d)^3 :=
    Real.norm_of_nonneg (by positivity)
  simp only [id_eq, e, four_ball hR hd]
  exact mul_le_of_le_one_right (by positivity) (retained_range R hd).2

/-- Difference integrand at a common loop momentum, never a difference
of two divergent four-dimensional integrals. -/
def subtraction (G : Fin 4 → SpinMatrix n) (m w W ε : ℝ) (p k : Spacetime)
    (u : Param) (l : FourSpace) :=
  rotated G m w ε p k u l - rotated G m W ε p k u l

theorem subtraction_meas (G : Fin 4 → SpinMatrix n) (m w W ε : ℝ) (p k : Spacetime) :
    Measurable (Function.uncurry (subtraction G m w W ε p k)) := by
  have h := (wickNum_cont G m p k).measurable
  unfold Function.uncurry at *
  unfold subtraction rotated euclidDen
  fun_prop

private theorem floor_bound {d : ℝ} (D : ℝ) (h : d ≤ D) (ε : ℝ) (l : FourSpace) :
    ‖l‖^2+d ≤ ‖euclidDen D ε l‖ := by
  refine le_trans (add_le_add le_rfl h) ?_
  simpa [euclidDen, sq] using Complex.re_le_norm (euclidDen D ε l)

private theorem normalized_growth (x : ℝ) {d : ℝ} (hd : 0 < d) :
    1+x^2 ≤ (1+1/d)*(x^2+d) := by
  field_simp
  nlinarith

/-- One absolute integrable majorant, for all ε and every parameter
in the square, derived from the subtraction and the matrix product. -/
theorem pv_bound (G : Fin 4 → SpinMatrix n) (hm : 0 < m) (ht : Q (k - p) < 0)
    (hw : 0 < w) (hW : w ≤ W) :
    ∃ f : FourSpace → ℝ, Integrable f ∧ ∀ u ∈ square, ∀ ε l,
      ‖subtraction G m w W ε p k u l‖ ≤ f l := by
  obtain ⟨K,hK,h⟩ := numerator_growth G m p k
  let d := min (m^2/4) (w/2)
  have hd : 0 < d := by unfold d; positivity
  let C := K*(1+1/d) * (W-w) * 3
  refine ⟨_, (radial_int hd).const_mul C, ?_⟩
  intro u hu ε l
  let D := delta m (Q (k-p)) w u
  let E := delta m (Q (k-p)) W u
  have ha : d ≤ D := delta_lower ht.le hw hu
  have hb : d ≤ E := le_trans (min_le_min le_rfl (div_le_div_of_nonneg_right hW
    (by norm_num : (0 : ℝ) ≤ 2))) (delta_lower ht.le (hw.trans_le hW) hu)
  have r : 0 < ‖l‖^2+d := by positivity
  have e := cube_diff _ _ r (floor_bound D ha ε l) (floor_bound E hb ε l)
  have b := e.trans (mul_le_mul_of_nonneg_right (delta_diff m (Q (k-p)) hW hu l ε)
    (by positivity))
  have a := (h u hu l).trans (mul_le_mul_of_nonneg_left (normalized_growth ‖l‖ hd) hK)
  have z := mul_le_mul a b (norm_nonneg _) (by positivity)
  simp only [subtraction, rotated, div_eq_mul_one_div (wickNum G m p k u l),
    ← mul_sub, norm_mul]
  apply z.trans_eq
  unfold C
  field_simp

end Zitter.Causal
