/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DressedDomain

/-!
# Analyticity without an assumed dispersion relation

The total spectral weight may be infinite. Only its first inverse
moment must be absolutely integrable. Local estimates on the complex
kernel justify differentiation under the integral.
-/

noncomputable section
namespace Zitter.Dressed
open Set Filter Topology MeasureTheory Complex

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f w : X → ℝ}

/-- The photon line for a given distribution of positive squared masses. -/
def resolvent (μ : Measure X) (f w : X → ℝ) (z : ℂ) :=
  ∫ i, (f i : ℂ) / (z - w i) ∂μ

private theorem scaled {x : ℂ} {a b d R : ℝ} (hb : 0 < b) (hd : 0 < d)
    (u : d ≤ ‖x - (b : ℂ)‖) (v : ‖x‖ ≤ R) :
    ‖(a : ℂ) / (x - b)‖ ≤ ‖a/b‖ * (1 + R/d) := by
  have r := (norm_nonneg x).trans v
  have p : 0 < ‖x - (b : ℂ)‖ := hd.trans_le u
  have l : b ≤ ‖x - (b : ℂ)‖ + R := by
    have k := norm_sub_norm_le (b : ℂ) x
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hb, norm_sub_rev] at k
    linarith
  rw [norm_div, norm_real, norm_div, Real.norm_eq_abs b, abs_of_pos hb]
  have t : b / ‖x - (b : ℂ)‖ ≤ 1 + R/d := by
    rw [div_le_iff₀ p, add_mul, one_mul]
    exact l.trans (add_le_add_right
      (by simpa [div_mul_cancel₀ R hd.ne'] using
        mul_le_mul_of_nonneg_left u (div_nonneg r hd.le)) _)
  calc
    _ = ‖a‖/b * (b / ‖x - (b : ℂ)‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by positivity)

variable (mf : Measurable f) (mw : Measurable w) (pos : ∀ᵐ i ∂μ, 0 < w i)
  (fin : Integrable (fun i => f i / w i) μ)
include mf mw pos fin

theorem resolvent_int {z : ℂ} (hz : z ∈ domain) :
    Integrable (fun i => (f i : ℂ)/(z-w i)) μ := by
  obtain ⟨d,hd,h⟩ := separated hz
  refine (fin.norm.mul_const (1+‖z‖/d)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [pos] with i hi
  exact scaled hi hd (h.self_of_nhds _ hi.le) le_rfl

theorem analytic_resolvent : AnalyticOnNhd ℂ (resolvent μ f w) domain := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) open_domain
  obtain ⟨d,hd,h⟩ := separated hz
  let R := ‖z‖+1
  let s := {x : ℂ | (∀ b : ℝ, 0 ≤ b → d ≤ ‖x - (b : ℂ)‖) ∧ ‖x‖ < R}
  have hs : s ∈ 𝓝 z := h.and
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖z‖ < R by unfold R; linarith)))
  let F (x : ℂ) (i : X) := (f i : ℂ)/(x-w i)
  let F' (x : ℂ) (i : X) := -(f i : ℂ)/(x-w i)^2
  have fm (x : ℂ) : Measurable (F x) := by unfold F; fun_prop
  have dm : Measurable (F' z) := by unfold F'; fun_prop
  have bound : ∀ᵐ i ∂μ, ∀ x ∈ s,
      ‖F' x i‖ ≤ ‖f i / w i‖ * ((1+R/d)/d) := by
    filter_upwards [pos] with i hi
    intro x hx
    have u := hx.1 (w i) hi.le
    have k := scaled (a := f i) hi hd u hx.2.le
    unfold F'
    rw [norm_div, norm_neg, norm_pow, sq, ← div_div, ← mul_div_assoc]
    rw [norm_div] at k
    exact div_le_div₀ (by unfold R; positivity) k hd u
  have deriv : ∀ᵐ i ∂μ, ∀ x ∈ s, HasDerivAt (fun x => F x i) (F' x i) x := by
    filter_upwards [pos] with i hi
    intro x hx
    have ne := norm_pos_iff.mp (hd.trans_le (hx.1 (w i) hi.le))
    simpa [F, F', Pi.div_def] using
      (hasDerivAt_const x (f i : ℂ)).div ((hasDerivAt_id' x).sub_const (w i : ℂ)) ne
  have a := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hs
    (Eventually.of_forall fun x => (fm x).aestronglyMeasurable)
    (resolvent_int mf mw pos fin hz) dm.aestronglyMeasurable bound
    (fin.norm.mul_const ((1+R/d)/d)) deriv
  exact a.2.differentiableAt.differentiableWithinAt


/-- Given the spacelike values, this spectral integral is a valid continuation. -/
theorem continues_resolvent {E : ℝ → ℝ}
    (eqn : ∀ t : ℝ, 0 < t → E t = ∫ i, f i * (t/(t+w i)) ∂μ) :
    Continues E (resolvent μ f w) := by
  refine ⟨analytic_resolvent mf mw pos fin, ?_⟩
  intro t ht
  rw [eqn t ht, ← integral_complex_ofReal, resolvent, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun i => ?_)
  push_cast
  rw [← neg_add', div_neg, neg_mul_neg]
  ring

end Zitter.Dressed
