/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.EuclideanLimit
import Zitter.VectorSpectrum

/-!
# Removing the cutoff inside a dispersive loop

The continuum need not have finite total weight. The static magnetic
weight is a common integrable majorant of the finite-radius vertices,
so we can remove the UV cutoff and take the soft limit simultaneously.
-/

noncomputable section
namespace Zitter.VectorMoment
open Vertex Set MeasureTheory Filter Topology Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {w s : X → ℝ}
variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m α R : ℝ} {p k : Spacetime}

/-- Spectral superposition of the raw four-ball vertices. -/
def cutSpectrum (μ : Measure X) (w s : X → ℝ) (R : ℝ) (A : Fin 4 → SpinMatrix n)
    (m α : ℝ) (p k : Spacetime) :=
  ∫ t, w t * cutoffVertex R A m (4*π*α) (s t*m^2) p k ∂μ

private theorem cut_meas (h : Relativistic C m) (hn : 0 < n) (hm : 0 < m)
    (hp : Q p = m ^ 2) (hk : Q k = m ^ 2) (ht : Q (k - p) < 0)
    (hR : 0 ≤ R) (ms : Measurable s) (ps : ∀ᵐ t ∂μ, 0 ≤ s t) (α : ℝ) :
    AEStronglyMeasurable
      (fun t => cutoffVertex R (gammaOf C) m (4*π*α) (s t*m^2) p k) μ := by
  let u := volume.restrict (Ioo (0 : ℝ) 1)
  have f : StronglyMeasurable (fun t : (X × ℝ) × ℝ =>
      regulated R m (Q (k-p)) (s t.1.1*m^2) t.1.2 t.2) := by
    apply Measurable.stronglyMeasurable
    unfold regulated vectorKernel retained offset
    fun_prop
  have g := (f.integral_prod_right' (ν := u)).integral_prod_right' (ν := u)
  refine (g.const_mul ((4*π*α)/(4*π^2))).aestronglyMeasurable.congr ?_
  filter_upwards [ps] with t ht'
  exact (cutoff_kernel h hm hp hk hn ht hR _ (mul_nonneg ht' (sq_nonneg m))).symm

/-- Domination by the static vertex is uniform in the radius and transfer. -/
theorem cutoff_dominated (h : Relativistic C m) (hn : 0 < n) (hm : 0 < m)
    (hp : Q p = m ^ 2) (hk : Q k = m ^ 2) (ht : Q (k - p) < 0)
    (hR : 0 ≤ R) (hα : 0 ≤ α) {z : ℝ} (hz : 0 ≤ z) :
    cutoffVertex R (gammaOf C) m (4*π*α) (z*m^2) p k ∈ Icc 0 (α/(2*π) * moment z) := by
  have hw := mul_nonneg hz (sq_nonneg m)
  constructor
  · rw [cutoff_kernel h hm hp hk hn ht hR _ hw]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ hv =>
      setIntegral_nonneg measurableSet_Ioo fun _ hr => ?_)
    obtain ⟨l,u,_⟩ := regulated_range hm ht.le hw hv hr R
    exact l.trans u
  · exact (cutoff_band h hm hp hk hn ht hR (by positivity) hw).2.trans
      (spacelike_band h hm hp hk hn ht hz hα).2

/-- One joint limit through a whole spectrum. The only convergence input
on the spectrum is integrability of its static magnetic response. -/
theorem cut_spectrum_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P K : ι → Spacetime} {A : ι → ℝ}
    (hn : 0 < n) (hm : 0 < m) (modes : OnShellModes C m) (hα : 0 ≤ α)
    (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0)) (uv : Tendsto A l atTop)
    (mw : Measurable w) (ms : Measurable s) (pw : ∀ᵐ t ∂μ, 0 ≤ w t)
    (ps : ∀ᵐ t ∂μ, 0 ≤ s t) (hi : Integrable (fun t => w t * moment (s t)) μ) :
    Tendsto (fun i => cutSpectrum μ w s (A i) (gammaOf C) m α (P i) (K i)) l
      (𝓝 (α/(2*π) * ∫ t, w t * moment (s t) ∂μ)) := by
  have h := (onShellModes_iff hm.ne').mp modes
  unfold cutSpectrum
  rw [← integral_const_mul (α/(2*π))]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => α/(2*π)*(w t * moment (s t))) ?_ ?_ (hi.const_mul _) ?_
  · filter_upwards [legs,uv.eventually (eventually_ge_atTop 0)] with i hi' hr
    exact mw.aestronglyMeasurable.mul (cut_meas h hn hm hi'.1 hi'.2.1 hi'.2.2 hr ms ps α)
  · filter_upwards [legs,uv.eventually (eventually_ge_atTop 0)] with i hi' hr
    filter_upwards [pw,ps] with t tw ts
    obtain ⟨a,b⟩ := cutoff_dominated h hn hm hi'.1 hi'.2.1 hi'.2.2 hr hα ts
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg tw a), mul_left_comm (α/(2*π))]
    exact mul_le_mul_of_nonneg_left b tw
  · filter_upwards [ps] with t ts
    rw [mul_left_comm (α/(2*π))]
    exact (joint_limit hn hm modes hα legs soft ts
      (Eventually.of_forall (fun _ => ts)) tendsto_const_nhds uv).const_mul _

end Zitter.VectorMoment
