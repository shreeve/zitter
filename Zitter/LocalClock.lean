/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CurrentClock

/-!
# A rigid relative rate at 2m forces zero scalar density

Allow an arbitrary common shift in both kinetic rates, with no
smoothness assumption on any choice of shift. Only the relative
rate is fixed on an open patch. On the part where the shift must
vanish, the time-space commutator would force the electric field
itself to vanish locally. Gauss then excludes positive density.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d : ℝ}
variable {x : Spacetime}

theorem slice_space (x : Spacetime) : slice (x 0) (fun i => x i.succ) = x := by
  funext i
  fin_cases i <;> rfl

/-- Vanishing common rate on an open patch forces zero charge there.
The relative rate in this lemma may be any constant 2d. -/
theorem zero_shift_local (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (p : kineticColumn q a ψ 0 =ᶠ[𝓝 x] fun y => d • β₀.mulVec (ψ y)) :
    waveCurrent (ψ x) 0 = 0 := by
  by_contra nz
  have nc := ((current_continuous 0).comp hψ.continuous).continuousAt.eventually_ne nz
  have e (i : Fin 3) : strength a i.succ 0 =ᶠ[𝓝 x] 0 := by
    filter_upwards [p.eventuallyEq_nhds, nc] with y py ny
    have p₀ : kineticColumn q a ψ 0 =ᶠ[𝓝 y] fun z =>
        (0:ℝ) • ψ z + d • β₀.mulVec (ψ z) := by simpa using py
    have h := (rate_projection eq (ha.of_le (by decide)) hψ p₀).1 i
    change waveCurrent (ψ y) 0 ≠ 0 at ny
    change strength a i.succ 0 y = 0
    simpa [hq, ny] using h
  let z (i : Fin 3) := x i.succ
  have t : Tendsto (slice (x 0)) (𝓝 z) (𝓝 x) := by
    have h := (smooth_slice (x 0)).continuous.tendsto z
    rwa [show slice (x 0) z = x from slice_space x] at h
  have v (i : Fin 3) : pd (fun y => strength a i.succ 0 (slice (x 0) y)) i z = 0 := by
    have w : (fun y => strength a i.succ 0 (slice (x 0) y)) =ᶠ[𝓝 z] 0 :=
      (e i).comp_tendsto t
    rw [pd, w.fderiv_eq]
    simp
  have h := gauss_slice src ha (x 0) z
  simp only [v, Finset.sum_const_zero, show slice (x 0) z = x from slice_space x] at h
  exact (mul_ne_zero hq nz) (neg_eq_zero.mp h.symm)

/-- If multiplying a continuous observable by every locally chosen
common shift gives zero, then the observable vanishes wherever the
wave has positive density. -/
theorem shift_annihilator (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    {f : Spacetime → ℝ} (hf : Continuous f) (nz : waveCurrent (ψ x) 0 ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, kineticColumn q a ψ 0 y =
      c • ψ y + d • β₀.mulVec (ψ y) ∧ c * f y = 0) : f x = 0 := by
  by_contra ne
  apply nz
  apply zero_shift_local (d := d) eq src ha hψ hq
  filter_upwards [h, hf.continuousAt.eventually_ne ne] with y hy ny
  obtain ⟨b, p, e⟩ := hy
  rw [(mul_eq_zero.mp e).resolve_right ny, zero_smul, zero_add] at p
  exact p

/-- On any open patch with exact relative rate 2m, the upper
and lower components have equal squared length pointwise. -/
theorem relative_clock_scalar (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hm : m ≠ 0)
    (rate : ∀ᶠ y in 𝓝 x, ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + m • β₀.mulVec (ψ y)) :
    scalarDensity (ψ x) = 0 := by
  by_cases nz : waveCurrent (ψ x) 0 = 0
  · exact abs_nonpos_iff.mp ((scalar_le_density _).trans_eq nz)
  apply shift_annihilator (d := m) eq src ha hψ hq
    (scalar_continuous.comp hψ.continuous) nz
  filter_upwards [rate.eventually_nhds] with y hy
  obtain ⟨b, p⟩ := hy.self_of_nhds
  refine ⟨b, p, ?_⟩
  change b * scalarDensity (ψ y) = 0
  rw [relative_rate_scalar eq hψ hm hy p, sub_self, zero_mul]

theorem clock_local (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (hx : x 0 ∈ Ioo 0 P) :
    ∀ᶠ y in 𝓝 x, ∃ c : ℝ, kineticColumn q a ψ 0 y =
      c • ψ y + d • β₀.mulVec (ψ y) := by
  have h : Continuous (fun y : Spacetime => y 0) := continuous_apply _
  filter_upwards [h.continuousAt (isOpen_Ioo.mem_nhds hx)] with y hy
  exact rate y hy

/-- With momentum-density return this relative clock could
only describe zero total energy, even over a very short interval. -/
theorem relative_clock_energy (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : m ≠ 0) (hq : q ≠ 0)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + m • β₀.mulVec (ψ y)) :
    E = 0 := by
  have e := recurrent_energy eq src ha hψ hd hp ret
  rw [energy] at e
  have z : (∫ z, scalarDensity (profile ψ z) ∂slab P) = 0 := by
    have es : slab P = (volume.prod volume).restrict (Ioo 0 P ×ˢ (univ : Set Space)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, restrict_Ioo_eq_restrict_Ioc]
    rw [es]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    exact relative_clock_scalar eq src ha hψ hq hm (clock_local (x := slice z.1 z.2) rate hz.1)
  unfold profile at z
  rw [z, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left hp.ne'

end Zitter.SelfField
