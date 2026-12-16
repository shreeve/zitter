/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalMoment

/-!
# Dispersive superpositions of the real-time vertex

The spectral masses are positive almost everywhere. The convergence
argument here also works for signed weights that are absolutely
integrable against the static moment. Positivity is needed separately
for the one-probe and three-moment inequalities.
-/

noncomputable section
namespace Zitter.Causal
open MeasureTheory Set Vertex VectorMoment Real Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {w s : X → ℝ}
variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {p k : Spacetime} {m α U z : ℝ}

/-- Integral of the Feynman boundary values. The heavy squared mass is
increased by the common amount U m² at each spectral mass. -/
def spectrum (μ : Measure X) (w s : X → ℝ) (U : ℝ) (G : Fin 4 → SpinMatrix n)
    (m α : ℝ) (p k : Spacetime) :=
  ∫ t, w t * boundary G m α (s t) U p k ∂μ

private theorem heavier (hz : 0 < z) (hU : 0 ≤ U) : moment (z+U) ≤ moment z := by
  have j := add_pos_of_pos_of_nonneg hz hU
  have d : 1 ≤ (z+U)/z := (one_le_div hz).mpr (le_add_of_nonneg_right hU)
  have a := (moment_scaled j.le d).1
  rw [show (z+U)/((z+U)/z) = z by field_simp] at a
  exact (div_le_div_iff_of_pos_right (div_pos j hz)).mp a

private theorem dominated (h : Relativistic C m) (hm : 0 < m) (hn : 0 < n)
    (hp : Q p = m ^ 2) (hk : Q k = m ^ 2) (ht : Q (k - p) < 0)
    (hα : 0 ≤ α) (hz : 0 < z) (hU : 0 ≤ U) :
    ‖boundary (gammaOf C) m α z U p k‖ ≤ α/(2*π) * moment z := by
  have a := spacelike_band h hm hp hk hn ht hz.le hα
  have b := spacelike_band h hm hp hk hn ht (add_nonneg hz.le hU) hα
  have c := photon_nonneg (div_nonneg (neg_nonneg.mpr ht.le) (sq_nonneg m))
  have e : 0 ≤ α/(2*π) := by positivity
  have l := (mul_nonneg c (mul_nonneg e (moment_nonneg hz.le))).trans a.1
  have r := (mul_nonneg c (mul_nonneg e (moment_nonneg (add_nonneg hz.le hU)))).trans b.1
  have t := b.2.trans (mul_le_mul_of_nonneg_left (heavier hz hU) e)
  rw [boundary_eq h hm hp hk hn ht hα hz hU, Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [a.2,l,r,t]

private theorem measurable_boundary (h : Relativistic C m) (hm : 0 < m) (hn : 0 < n)
    (hp : Q p = m ^ 2) (hk : Q k = m ^ 2) (ht : Q (k - p) < 0)
    (hα : 0 ≤ α) (hU : 0 ≤ U) (ms : Measurable s) (ps : ∀ᵐ t ∂μ, 0 < s t) :
    AEStronglyMeasurable (fun t => boundary (gammaOf C) m α (s t) U p k) μ := by
  let g := fun v => vertexIntegral (gammaOf C) m (4*π*α) (max 0 v*m^2) p k
  have c : Continuous g := (spacelike_continuous h hm hp hk hn ht α).comp_continuous
    (continuous_const.max continuous_id) (fun _ => mem_Ici.mpr (le_max_left _ _))
  have a := c.measurable.comp ms
  have b := c.measurable.comp (ms.add_const U)
  refine (a.sub b).aestronglyMeasurable.congr ?_
  filter_upwards [ps] with t ts
  simp only [g, Pi.sub_apply, Function.comp_apply, max_eq_right ts.le,
    max_eq_right (add_nonneg ts.le hU), boundary_eq h hm hp hk hn ht hα ts hU]

/-- Remove the heavy copy and the external momentum simultaneously,
after the energy prescription, with no finite-total-weight assumption. -/
theorem spectrum_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P K : ι → Spacetime} {A : ι → ℝ}
    (hn : 0 < n) (hm : 0 < m) (modes : OnShellModes C m) (hα : 0 ≤ α)
    (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0)) (uv : Tendsto A l atTop)
    (mw : Measurable w) (ms : Measurable s) (ps : ∀ᵐ t ∂μ, 0 < s t)
    (hi : Integrable (fun t => w t * moment (s t)) μ) :
    Tendsto (fun i => spectrum μ w s (A i) (gammaOf C) m α (P i) (K i)) l
      (𝓝 (α/(2*π) * ∫ t, w t * moment (s t) ∂μ)) := by
  have h := (onShellModes_iff hm.ne').mp modes
  unfold spectrum
  rw [← integral_const_mul (α/(2*π))]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => α/(2*π)*‖w t * moment (s t)‖) ?_ ?_ (hi.norm.const_mul _) ?_
  · filter_upwards [legs,uv.eventually (eventually_ge_atTop 0)] with i e u
    exact mw.aestronglyMeasurable.mul (measurable_boundary h hm hn e.1 e.2.1 e.2.2 hα u ms ps)
  · filter_upwards [legs,uv.eventually (eventually_ge_atTop 0)] with i e u
    filter_upwards [ps] with t ts
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (moment_nonneg ts.le), mul_left_comm (α/(2*π))]
    exact mul_le_mul_of_nonneg_left (dominated h hm hn e.1 e.2.1 e.2.2 hα ts u) (norm_nonneg _)
  · filter_upwards [ps] with t ts
    rw [mul_left_comm (α/(2*π))]
    exact (causal_moment hn hm modes hα legs soft ts.le (Eventually.of_forall (fun _ => ts))
      tendsto_const_nhds uv).const_mul _

end Zitter.Causal
