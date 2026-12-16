/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VectorLimit

/-!
# The static limit through an entire spectrum of massive vectors

For nonnegative weights the massless form factor supplies a uniform
lower factor at finite momentum. The resulting squeeze permits infinite
total spectral weight whenever the static moment itself is integrable.
-/

noncomputable section
namespace Zitter.VectorMoment
open Vertex Real Set MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {w s : X → ℝ}
variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m α : ℝ} {p k : Spacetime}

/-- A positive superposition of the projected vertices before the static
limit. The physical dispersion prescription is an input. -/
def superpose (μ : Measure X) (w s : X → ℝ) (A : Fin 4 → SpinMatrix n)
    (m α : ℝ) (p k : Spacetime) :=
  ∫ t, w t * vertexIntegral A m (4*π*α) (s t*m^2) p k ∂μ

theorem photon_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ photonShape x := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro v hv
  have := (MassScale.vpPair_range hv).1
  positivity

/-- A finite-transfer interval. The lower factor is the massless form factor.
No finite total weight is required. -/
theorem spectral_band (h : Relativistic C m) (hm : 0 < m) (hn : 0 < n) (hα : 0 ≤ α)
    (hp : Q p = m ^ 2) (hk : Q k = m ^ 2) (ht : Q (k - p) < 0)
    (mw : Measurable w) (ms : Measurable s) (pw : ∀ᵐ t ∂μ, 0 ≤ w t)
    (ps : ∀ᵐ t ∂μ, 0 ≤ s t) (hi : Integrable (fun t => w t * moment (s t)) μ) :
    let a := α/(2*π) * ∫ t, w t * moment (s t) ∂μ
    Integrable (fun t => w t * vertexIntegral (gammaOf C) m (4*π*α) (s t*m^2) p k) μ ∧
    superpose μ w s (gammaOf C) m α p k ∈ Icc (photonShape (-Q (k - p)/m^2) * a) a := by
  let g := fun u => vertexIntegral (gammaOf C) m (4*π*α) (u*m^2) p k
  let f := fun t => w t * g (s t)
  let x := -Q (k - p)/m^2
  let u := fun t => α/(2*π) * (w t * moment (s t))
  have c : Continuous (fun v => g (max 0 v)) :=
    (spacelike_continuous h hm hp hk hn ht α).comp_continuous
      (continuous_const.max continuous_id) (fun _ => mem_Ici.mpr (le_max_left _ _))
  have m' : AEStronglyMeasurable f μ := by
    refine ((mw.mul (c.measurable.comp ms)).aestronglyMeasurable).congr ?_
    filter_upwards [ps] with t pt
    simp only [Pi.mul_apply, Function.comp_apply, max_eq_right pt, f]
  have nonneg : 0 ≤ photonShape x :=
    photon_nonneg (div_nonneg (neg_nonneg.mpr ht.le) (sq_nonneg m))
  have bounds : ∀ᵐ t ∂μ, f t ∈ Icc (photonShape x * u t) (u t) := by
    filter_upwards [pw,ps] with t tw ts
    obtain ⟨l,r⟩ := spacelike_band h hm hp hk hn ht ts hα
    unfold f u g x
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left l tw],
      by linarith only [mul_le_mul_of_nonneg_left r tw]⟩
  have iu : Integrable u μ := hi.const_mul _
  have i : Integrable f μ := by
    refine iu.mono' m' ?_
    filter_upwards [bounds,pw,ps] with t ht' tw ts
    have pos : 0 ≤ u t := mul_nonneg (by positivity) (mul_nonneg tw (moment_nonneg ts))
    exact (Real.norm_of_nonneg ((mul_nonneg nonneg pos).trans ht'.1)).trans_le ht'.2
  have l := integral_mono_ae (iu.const_mul (photonShape x)) i (bounds.mono fun _ b => b.1)
  have r := integral_mono_ae i iu (bounds.mono fun _ b => b.2)
  unfold u at l r
  rw [integral_const_mul, integral_const_mul] at l
  rw [integral_const_mul] at r
  exact ⟨i,l,r⟩

/-- The soft limit commutes with positive spectral superposition under an
integrable static response, for every on-shell spacelike approach. -/
theorem spectral_limit {ι : Type*} {l : Filter ι} {P K : ι → Spacetime}
    (hn : 0 < n) (hm : 0 < m) (modes : OnShellModes C m) (hα : 0 ≤ α)
    (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0))
    (mw : Measurable w) (ms : Measurable s) (pw : ∀ᵐ t ∂μ, 0 ≤ w t)
    (ps : ∀ᵐ t ∂μ, 0 ≤ s t) (hi : Integrable (fun t => w t * moment (s t)) μ) :
    Tendsto (fun i => superpose μ w s (gammaOf C) m α (P i) (K i)) l
      (𝓝 (α/(2*π) * ∫ t, w t * moment (s t) ∂μ)) := by
  let a := α/(2*π) * ∫ t, w t * moment (s t) ∂μ
  have arg : Tendsto (fun i => -Q (K i - P i)/m^2) l (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using soft.neg.div_const (m^2), ?_⟩
    filter_upwards [legs] with i hi'
    exact div_nonneg (neg_nonneg.mpr hi'.2.2.le) (sq_nonneg m)
  have band : ∀ᶠ i in l, superpose μ w s (gammaOf C) m α (P i) (K i) ∈
      Icc (photonShape (-Q (K i - P i)/m^2) * a) a := by
    filter_upwards [legs] with i hi'
    exact (spectral_band ((onShellModes_iff hm.ne').mp modes) hm hn hα
      hi'.1 hi'.2.1 hi'.2.2 mw ms pw ps hi).2
  have t := (shape_limit.comp arg).mul_const a
  rw [one_mul] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
    (band.mono fun _ b => b.1) (band.mono fun _ b => b.2)

end Zitter.VectorMoment
