/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalIntegral
import Zitter.EuclideanLimit

/-!
# Equivalence with the Euclidean four-ball prescription

Split the regulated difference only on a finite ball. Take its radius to
infinity using absolute convergence of the difference and the independently
proved four-ball limits of the two individual Pauli coefficients.
-/

noncomputable section
namespace Zitter.Causal
open MeasureTheory Vertex Real Metric Set Filter Topology

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m w W e2 : ℝ} {p k : Spacetime}

private def inside (R : ℝ) : Set (Param × FourSpace) :=
  univ ×ˢ ball 0 R

private theorem cover : AECover (area.prod volume) atTop inside := by
  constructor
  · apply Eventually.of_forall
    intro a
    filter_upwards [eventually_gt_atTop (dist a.2 0)] with R hR
    exact ⟨mem_univ _, mem_ball.mpr hR⟩
  · intro R
    rw [show inside R = Prod.snd ⁻¹' ball (0 : FourSpace) R by ext; simp [inside]]
    exact measurable_snd measurableSet_ball

private theorem restrict_inside (R : ℝ) :
    (area.prod volume).restrict (inside R) =
      area.prod (volume.restrict (ball (0 : FourSpace) R)) := by
  rw [inside, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem inside_int (G : Fin 4 → SpinMatrix n) (hm : 0 < m) (ht : Q (k - p) < 0)
    (hw : 0 < w) (R : ℝ) :
    IntegrableOn (Function.uncurry (rotated G m w 0 p k)) (inside R) (area.prod volume) := by
  rw [IntegrableOn, restrict_inside, area, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have h : ContinuousOn (Function.uncurry (rotated G m w 0 p k))
      (square ×ˢ closedBall (0 : FourSpace) R) := by
    have d : Continuous (fun a : Param × FourSpace =>
        euclidDen (delta m (Q (k-p)) w a.1) 0 a.2 ^ 3) := by
      unfold euclidDen
      fun_prop
    exact (wickNum_cont G m p k).continuousOn.div d.continuousOn fun a ha =>
      pow_ne_zero _ (euclid_nonzero (delta_pos hm ht.le hw ha.1) _ _)
  exact (h.integrableOn_compact (compact_square.prod (isCompact_closedBall _ _))).mono_set
    (prod_mono Subset.rfl ball_subset_closedBall)

private theorem inside_value (G : Fin 4 → SpinMatrix n) (hm : 0 < m) (ht : Q (k - p) < 0)
    (hw : 0 < w) (R e2 : ℝ) :
    -e2/(2*π)^4 * (∫ a in inside R, Function.uncurry (rotated G m w 0 p k) a
      ∂area.prod volume).re = cutoffVertex R G m e2 w p k := by
  have h := inside_int G hm ht hw R
  rw [IntegrableOn, restrict_inside] at h
  have r : Integrable (fun a => (Function.uncurry (rotated G m w 0 p k) a).re)
      (area.prod (volume.restrict (ball (0 : FourSpace) R))) := h.re
  rw [restrict_inside, ← show (∫ a, (Function.uncurry (rotated G m w 0 p k) a).re
    ∂area.prod (volume.restrict (ball (0 : FourSpace) R))) =
      (∫ a, Function.uncurry (rotated G m w 0 p k) a
        ∂area.prod (volume.restrict (ball (0 : FourSpace) R))).re from integral_re h,
    integral_prod _ r, square_integral r.integral_prod_left, cutoffVertex]
  have f (u : Param) (l : FourSpace) :
      (rotated G m w 0 p k u l).re =
        2*u.2 * (1 / (‖l‖^2+delta m (Q (k-p)) w u)^3 *
          readShell G m p k (wickTriangle G m p k (translation p k u) l)) := by
    rw [rotated, euclidDen, Complex.ofReal_zero, zero_mul, sub_zero,
      ← Complex.ofReal_pow, Complex.div_ofReal_re, wickNum, Complex.mul_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, project_real]
    ring
  simp only [Function.uncurry, f, integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, translation, delta]

/-- Evaluate the original real-time amplitude in terms of the proved
magnetic kernel. The causal limit is taken last at fixed positive masses. -/
theorem feynman_vertex (h : Relativistic C m) (hm : 0 < m) (hp : Q p = m ^ 2)
    (hk : Q k = m ^ 2) (hn : 0 < n) (ht : Q (k - p) < 0)
    (he : 0 ≤ e2) (hw : 0 < w) (hW : w ≤ W) :
    Tendsto (fun ε => amplitude (gammaOf C) m e2 w W ε p k) (𝓝[>] 0)
      (𝓝 (vertexIntegral (gammaOf C) m e2 w p k - vertexIntegral (gammaOf C) m e2 W p k)) := by
  have a := (cover.integral_tendsto_of_countably_generated
    (subtraction_int (gammaOf C) hm ht hw hW 0))
  have b := (Complex.continuous_re.continuousAt.tendsto.comp a).const_mul (-e2/(2*π)^4)
  have c := (cutoff_removed h hm hp hk hn ht he hw.le).sub
    (cutoff_removed h hm hp hk hn ht he (hw.le.trans hW))
  have z := causal_limit (gammaOf C) hm hp hk ht hw hW e2
  suffices e : ∀ R : ℝ, cutoffVertex R (gammaOf C) m e2 w p k -
      cutoffVertex R (gammaOf C) m e2 W p k = -e2/(2*π)^4 *
        (∫ a in inside R, Function.uncurry (subtraction (gammaOf C) m w W 0 p k) a
          ∂area.prod volume).re by
    rw [tendsto_nhds_unique b (c.congr' (Eventually.of_forall e))] at z
    exact z
  intro R
  rw [← inside_value _ hm ht hw, ← inside_value _ hm ht (hw.trans_le hW)]
  have l := inside_int (gammaOf C) hm ht hw R
  have r := inside_int (gammaOf C) hm ht (hw.trans_le hW) R
  rw [show Function.uncurry (subtraction (gammaOf C) m w W 0 p k) =
      fun a => Function.uncurry (rotated (gammaOf C) m w 0 p k) a -
        Function.uncurry (rotated (gammaOf C) m W 0 p k) a from rfl,
    integral_sub l r, Complex.sub_re, mul_sub]

end Zitter.Causal
