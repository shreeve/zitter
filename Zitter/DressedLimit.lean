/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DressedFubini

/-!
# The causal regulator is removed outside both loop integrations

The mass threshold and inverse moment yield an ε-independent absolute
bound for the result of energy and spatial integration. The causal
boundary value therefore commutes with the spectral integral.
-/

noncomputable section
namespace Zitter.Dressed
open Causal Vertex MeasureTheory Filter Topology Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f w : X → ℝ}
  {n : ℕ} {C : Fin 4 → SpinMatrix n} {m b α U : ℝ} {p k : Spacetime}

/-- Boundary value of the diagram with the polarization already
inserted in the integrand. The increment U is in units of m². -/
def value (P : ℂ → ℂ) (U : ℝ) (G : Fin 4 → SpinMatrix n) (m α : ℝ)
    (p k : Spacetime) :=
  limUnder (𝓝[>] 0) (fun ε => diagram P (U*m^2) G m α ε p k)

/-- At nonzero spacelike transfer it is valid to take ε to zero
after energy, spatial and spectral integrations. -/
theorem diagram_limit [SFinite μ] (h : Relativistic C m) (hm : 0 < m) (hn : 0 < n)
    (hp : Q p = m ^ 2) (hk : Q k = m ^ 2) (ht : Q (k - p) < 0)
    (hα : 0 ≤ α) (hU : 0 ≤ U)
    (mf : Measurable f) (mw : Measurable w) (hb : 0 < b)
    (floor : ∀ᵐ i ∂μ, b ≤ w i) (fin : Integrable (fun i => f i / w i) μ) :
    Tendsto (fun ε => diagram (resolvent μ f w) (U*m^2) (gammaOf C) m α ε p k)
      (𝓝[>] 0) (𝓝 (Causal.spectrum μ f (fun i => w i / m^2) U (gammaOf C) m α p k)) := by
  let G := gammaOf C
  let V := U*m^2
  have hV : 0 ≤ V := by unfold V; positivity
  let e2 := 4*π*α
  let r := e2/(2*π)^4
  have hr : 0 ≤ r := by unfold r e2; positivity
  let J (ε : ℝ) (i : X) := f i * amplitude G m e2 (w i) (w i+V) ε p k
  have e : (fun ε => diagram (resolvent μ f w) (U*m^2) G m α ε p k)
      =ᶠ[𝓝[>] 0] (fun ε => ∫ i, J ε i ∂μ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (spatial_exchange mf mw hb floor fin G hm hp hk ht hε hV α).2
  obtain ⟨B,hB,d⟩ := spatial_decay G hm hp hk ht hb hV
  rw [tendsto_congr' e]
  unfold Causal.spectrum
  refine tendsto_integral_filter_of_dominated_convergence
    (fun i => ‖f i / w i‖ * (r*B)) ?_ ?_ (fin.norm.mul_const _) ?_
  · exact Eventually.of_forall fun ε =>
      (mf.mul (amplitude_meas G m e2 ε V p k mw)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [floor] with i hi
    have hw := hb.trans_le hi
    have u : ‖amplitude G m e2 (w i) (w i+V) ε p k‖ ≤ r * (B / w i) := by
      rw [amplitude, norm_mul, Real.norm_of_nonneg hr]
      refine mul_le_mul_of_nonneg_left ?_ hr
      rw [Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans
        ((norm_integral_le_integral_norm _).trans (d _ hi ε hε))
    unfold J
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left u (norm_nonneg (f i))).trans_eq
    rw [norm_div, Real.norm_eq_abs (w i), abs_of_pos hw]
    ring
  filter_upwards [floor] with i hi
  have hw := hb.trans_le hi
  have hu : 0 < w i / m^2 := by positivity
  have t := feynman_vertex h hm hp hk hn ht (show 0 ≤ e2 by unfold e2; positivity)
    hw (le_add_of_nonneg_right hV)
  rw [boundary_eq h hm hp hk hn ht hα hu hU,
    add_mul, div_mul_cancel₀ _ (by positivity : m^2 ≠ 0)]
  exact t.const_mul (f i)

end Zitter.Dressed
