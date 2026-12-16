/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VertexRadial
import Zitter.ScreenDerivative

/-!
# The one-loop Pauli form factor at every spacelike transfer

Write x = -q²/m². Only the elementary one-loop polarization integrals
are used from ScreenDerivative. No mass equation or cutoff enters.
-/

noncomputable section
namespace Zitter.Vertex

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}
open Set Real MeasureTheory MassScale Filter Topology

/-- Normalized Pauli shape for a massless virtual photon. -/
def photonShape (x : ℝ) : ℝ := ∫ v : ℝ in 0..1, 1 / (1 + x * vpPair v)

private theorem weight_integral : (∫ r : ℝ in 0..1, 1-r) = 1/2 := by
  have diff (r : ℝ) : HasDerivAt (fun u : ℝ => u-u^2/2) (1-r) r := by
    have d := hasDerivAt_id' r
    refine (d.sub ((d.fun_pow 2).div_const 2)).congr_deriv ?_
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => diff r)
    ((show Continuous (fun r : ℝ => 1-r) by fun_prop).intervalIntegrable _ _)]
  norm_num

private theorem photon_kernel {t : ℝ} (hm : m ≠ 0) (ht : t ≤ 0)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (∫ r : ℝ in 0..1, vectorKernel m t 0 v r) =
      1 / (1 + (-t/m^2) * vpPair v) * (1/2) := by
  rw [← weight_integral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro r hr
  have hr0 := hr.1
  have den : 0 < m^2 - t*v*(1-v) := sub_pos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht hv.1)
      (sub_nonneg.mpr hv.2)).trans_lt (sq_pos_of_ne_zero hm))
  have eq : 1 + (-t/m^2) * vpPair v = (m^2 - t*v*(1-v))/m^2 := by
    unfold vpPair
    field_simp
    ring
  simp only [vectorKernel, mul_zero, add_zero, eq]
  field_simp

/-- The mass dependence of the original projected integral is entirely
through -q²/m² when the photon is massless. -/
theorem vertex_shape (h : Relativistic C m) (hm : m ≠ 0) (hp : Q p = m ^ 2)
    (hk : Q k = m ^ 2) (hn : 0 < n) (ht : Q (k - p) < 0) (α : ℝ) :
    vertexIntegral (gammaOf C) m (4*π*α) 0 p k =
      α / (2*π) * photonShape (-Q (k-p) / m^2) := by
  rw [vertex_kernel h hm hp hk hn ht _ le_rfl]
  have e : (∫ v : ℝ in 0..1, ∫ r : ℝ in 0..1, vectorKernel m (Q (k - p)) 0 v r) =
      photonShape (-Q (k-p)/m^2) * (1/2) := by
    rw [photonShape, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr (fun _ hv =>
      photon_kernel hm ht.le (by rwa [uIcc_of_le zero_le_one] at hv))
  rw [e]
  have nz := pi_pos
  field_simp

/-- A shared Feynman parameter gives an exact relation with the one-species,
equal-mass polarization slope. The normalization of vpSlope is 3π/α. -/
theorem shape_polarization {x : ℝ} (hx : 0 ≤ x) :
    photonShape x = 1 - x / 6 * (1 - vpSlope x) := by
  have c : Continuous (fun v => 6 * vpPair v) := by fun_prop
  have d := (vp_integrable hx).2
  have one : (∫ _ : ℝ in 0..1, (1:ℝ)) = 1 := by simp
  calc
    _ = ∫ v : ℝ in 0..1, 1 - x/6 *
        (6 * vpPair v - 6 * vpPair v * (x * vpPair v / (1 + x * vpPair v))) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le zero_le_one] at hv
      have hv0 := (vpPair_range hv).1
      dsimp only
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (((c.intervalIntegrable _ _).sub d).const_mul _), one,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          (c.intervalIntegrable _ _) d, vp_normalization, vpSlope]

/-- The same identity stated with a genuine derivative of the one-loop
polarization function. -/
theorem shape_derivative {x : ℝ} (hx : 0 < x) :
    photonShape x = 1 - x / 6 * (1 - x * deriv vpLog x) := by
  rw [shape_polarization hx.le, (vp_log_deriv hx).deriv, mul_div_cancel₀ _ hx.ne']

theorem shape_at_zero : photonShape 0 = 1 := by simp [photonShape]

/-- Uniform bound on the loss of the magnetic response at small spacelike transfer. -/
theorem shape_bounds {x : ℝ} (hx : 0 ≤ x) : 1 - x/6 ≤ photonShape x ∧ photonShape x ≤ 1 := by
  rw [shape_polarization hx]
  obtain ⟨h0,h1⟩ := vp_slope_range hx
  constructor <;> nlinarith

theorem shape_limit : Tendsto photonShape (𝓝[≥] 0) (𝓝 1) := by
  have lo : Tendsto (fun x : ℝ => 1 - x/6) (𝓝[≥] 0) (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[≥] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0:ℝ)))
    simpa using (h.div_const (6:ℝ)).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun _ hx => (shape_bounds hx).1)
    (eventually_mem_nhdsWithin.mono fun _ hx => (shape_bounds hx).2)

end Zitter.Vertex
