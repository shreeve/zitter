/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ClockWitness

/-!
# A visible relative clock reads the Dirac mass

For a prescribed real electromagnetic potential, a finite spinor
with a genuine relative rate must have d = m. No measurement of
the potential, charge parameter or common phase enters the test.
The compatibility argument works locally in time.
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
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}

private abbrev plus := CorrelationCircle.P

/-- The difference of the sector densities is also time independent. -/
theorem clock_scalar_fixed (hψ : ContDiff ℝ 1 ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (hr : r ∈ Ioo 0 P) (y : Space) :
    scalarDensity (ψ (slice t y)) = scalarDensity (ψ (slice r y)) := by
  have comm : β₀ * plus = plus * β₀ := by
    unfold plus CorrelationCircle.P
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
  have e : waveCurrent (plus.mulVec (ψ (slice t y))) 0 =
      waveCurrent (plus.mulVec (ψ (slice r y))) 0 := by
    apply clock_density_fixed (q := q) (a := a) (d := d) (mulVec_smooth plus hψ) _ ht hr y
    intro z hz
    obtain ⟨c,p⟩ := rate z hz
    refine ⟨c, ?_⟩
    have h := congrArg (Matrix.mulVec plus) p
    rw [kineticColumn, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← comm, ← Matrix.mulVec_mulVec] at h
    rw [kineticColumn, mulVec_first plus hψ]
    exact h
  rw [(beta_weights _).1, (beta_weights _).1] at e
  have h : waveCurrent (ψ (slice t y)) 0 = waveCurrent (ψ (slice r y)) 0 :=
    clock_density_fixed hψ rate ht hr y
  linarith

private theorem off_mass_static (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (hd : d ≠ 0) (hne : m ≠ d)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (hr : r ∈ Ioo 0 P) (y : Space) :
    (sectorOverlap (ψ (slice t y))).im = (sectorOverlap (ψ (slice r y))).im := by
  have h : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  have w : waveCurrent (ψ (slice t y)) 0 = waveCurrent (ψ (slice r y)) 0 :=
    clock_density_fixed h rate ht hr y
  by_cases hn : waveCurrent (ψ (slice r y)) 0 = 0
  · rw [density_zero (w.trans hn), density_zero hn]
  obtain ⟨k,p⟩ := rate (slice t y) ht
  obtain ⟨l,v⟩ := rate (slice r y) hr
  have e := relative_rate_scalar eq hψ hd (clock_local rate ht) p
  have f := relative_rate_scalar eq hψ hd (clock_local rate hr) v
  have a := mul_ne_zero (sub_ne_zero.mpr hne) hn
  rw [w, clock_scalar_fixed h rate ht hr] at e
  have ne := mul_ne_zero_iff.mp (f.trans_ne a)
  have b : k = l := mul_right_cancel₀ ne.2 (e.trans f.symm)
  subst k
  exact mul_left_cancel₀ ne.1 (shifted_overlap eq h rate ht hr p v)

/-- Away from resonance, time independence of cσ and c Im z forces
Im z to be constant. The rotating overlap must then vanish. This
step needs no Maxwell equation or spatial integrability. -/
theorem off_mass_orthogonal (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (hd : d ≠ 0) (hne : m ≠ d)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (y : Space) :
    sectorOverlap (ψ (slice t y)) = 0 := by
  have diff := hψ.differentiable (by decide)
  have hn := mul_ne_zero (two_ne_zero (α := ℝ)) hd
  have w (s : ℝ) (hs : s ∈ Ioo 0 P) : (sectorOverlap (ψ (slice s y))).re = 0 := by
    obtain ⟨k,p⟩ := rate (slice s y) hs
    have der := (overlap_parts diff p).1
    have z : HasDerivAt (fun u => (sectorOverlap (ψ (slice u y))).im) 0 s := by
      apply (hasDerivAt_const s (sectorOverlap (ψ (slice s y))).im).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact off_mass_static eq hψ hd hne rate hr hs y
    exact (mul_eq_zero.mp (der.unique z)).resolve_left hn
  obtain ⟨k,p⟩ := rate (slice t y) ht
  have z : HasDerivAt (fun u => (sectorOverlap (ψ (slice u y))).re) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact w r hr
  have b := (overlap_parts diff p).2.unique z
  exact Complex.ext (w t ht) ((mul_eq_zero.mp b).resolve_left (neg_ne_zero.mpr hn))

/-- Nonzero overlap occurs somewhere on every interior slice when
both sectors are present together once. -/
theorem clock_visible_overlap (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (hd : d ≠ 0)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (hr : r ∈ Icc 0 P) (hi : Integrable (fun y => waveCurrent (ψ (slice r y)) 0))
    (hx : x 0 ∈ Ioo 0 P) (hu : upperWeight (ψ x) * lowerWeight (ψ x) ≠ 0)
    (ht : t ∈ Ioo 0 P) :
    ∃ y : Space, sectorOverlap (ψ (slice t y)) ≠ 0 := by
  by_contra! h
  have orth (z : Spacetime) (hz : z 0 ∈ Ioo 0 P) : sectorOverlap (ψ z) = 0 := by
    have e := overlap_turn (hψ.differentiable (by decide)) rate hz ht (fun i => z i.succ)
    rwa [slice_space, h, mul_zero] at e
  have f : Integrable (fun y => waveCurrent (ψ (slice (x 0) y)) 0) := by
    simp_rw [clock_closed_density (hψ.of_le (by decide)) rate hx hr]
    exact hi
  have e := orthogonal_product_zero eq hψ hd rate orth hx f (fun i => x i.succ)
  rw [slice_space] at e
  exact hu e

/-- If both sectors occur together even once on a finite rigid
clock, its signed half-rate is the mass. A real external potential
is arbitrary. The density need be integrable at only one time. -/
theorem relative_clock_mass (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (hd : d ≠ 0)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (hr : r ∈ Icc 0 P) (hi : Integrable (fun y => waveCurrent (ψ (slice r y)) 0))
    (hx : x 0 ∈ Ioo 0 P) (hu : upperWeight (ψ x) * lowerWeight (ψ x) ≠ 0) :
    m = d := by
  by_contra hne
  obtain ⟨y,h⟩ := clock_visible_overlap eq hψ hd rate hr hi hx hu hx
  exact h (off_mass_orthogonal eq hψ hd hne rate hx y)

theorem pure_arm {u : Col} (h : upperWeight u * lowerWeight u = 0) (i j : Fin 4) :
    clockArm u i j = 0 := by
  rcases mul_eq_zero.mp h with w | w
  · simp [clockArm, pure_lower w]
  · simp [clockArm, pure_upper w]

/-- An observable relative rate in the full matrix determines the
mass in any prescribed real potential. The nonzero arm prevents a
single β sector from appearing to satisfy every relative rate. -/
theorem readout_mass (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (hd : d ≠ 0)
    (sig : ∀ z : Spacetime, z 0 ∈ Ioo 0 P → ∀ i j, clockSignal ψ z i j =
      d • clockArm (ψ z) i j)
    (hr : r ∈ Icc 0 P) (hi : Integrable (fun y => waveCurrent (ψ (slice r y)) 0))
    (hx : x 0 ∈ Ioo 0 P) {i j : Fin 4} (hu : clockArm (ψ x) i j ≠ 0) :
    m = d :=
  relative_clock_mass eq hψ hd (clock_readout_rates (hψ.of_le (by decide)) sig q a)
    hr hi hx (fun h => hu (pure_arm h i j))

end Zitter.SelfField
