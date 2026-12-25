/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMassConvex

/-!
# Magnetic stability under convergence of the energies
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m B : ℝ} {ι : Type*} {l : Filter ι}

/-- Squeezing the derivative of a convex energy between the left and
right secants. The convergence assumption is pointwise in positive mass. -/
theorem slope_limit {E : ι → ℝ → ℝ} {F : ℝ → ℝ} {D : ι → ℝ} {d : ℝ} (hm : 0 < m)
    (c : ∀ᶠ i in l, ConvexOn ℝ (Ioi 0) (E i))
    (h : ∀ᶠ i in l, HasDerivAt (E i) (D i) m)
    (v : ∀ n, 0 < n → Tendsto (fun i => E i n) l (𝓝 (F n)))
    (j : HasDerivAt F d m) : Tendsto D l (𝓝 d) := by
  obtain ⟨a, b⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp j
  have t (n : ℝ) (hn : 0 < n) :
      Tendsto (fun i => slope (E i) m n) l (𝓝 (slope F m n)) := by
    simp only [slope_def_field]
    exact ((v _ hn).sub (v _ hm)).div_const _
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨n, nm, hn, k⟩ := ((show ∀ᶠ n in 𝓝[<] m, n < m from self_mem_nhdsWithin).and
      ((show ∀ᶠ n in 𝓝[<] m, 0 < n from mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm)).and
        (a.eventually (lt_mem_nhds hx)))).exists
    filter_upwards [c, h, (t n hn).eventually (lt_mem_nhds k)] with i p q y
    have u := p.slope_le_of_hasDerivAt hn hm nm q
    rw [slope_comm] at u
    exact lt_of_lt_of_le y u
  intro x hx
  obtain ⟨n, mn, k⟩ := ((show ∀ᶠ n in 𝓝[>] m, m < n from self_mem_nhdsWithin).and
    (b.eventually (gt_mem_nhds hx))).exists
  have hn := hm.trans mn
  filter_upwards [c, h, (t n hn).eventually (gt_mem_nhds k)] with i p q y
  exact lt_of_le_of_lt (p.le_slope_of_hasDerivAt hm hn mn q) y

/-- Energy convergence can be proved by comparison of potentials alone.
The g factor then converges without assumptions on convergence of the waves. -/
theorem magnetic_limit (μ : ι → Measure ℝ≥0) [∀ i, IsFiniteMeasure (μ i)]
    (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (hm : 0 < m) (hB : B ≠ 0)
    (z : 0 < ν.real univ) (u : ν.real univ < 1)
    (k : ∀ᶠ i in l, 0 < (μ i).real univ ∧ (μ i).real univ < 1)
    (t : ∀ n, 0 < n → Tendsto (fun i => (orbital (μ i) n).E) l (𝓝 (orbital ν n).E)) :
    Tendsto (fun i => magneticG (μ i) B m) l (𝓝 (magneticG ν B m)) := by
  let E := fun i n => (orbital (μ i) n).E
  let F := fun n => (orbital ν n).E
  have s : Tendsto (fun i => deriv (E i) m) l (𝓝 (deriv F m)) := by
    refine slope_limit hm (k.mono fun i hi => mass_convex (μ i) hi.1 hi.2) ?_ t ?_
    · filter_upwards [k] with i hi
      exact (mass_derivative (μ i) hm hi.1 hi.2).differentiableAt.hasDerivAt
    exact (mass_derivative ν hm z u).differentiableAt.hasDerivAt
  rw [magnetic_derivative ν hm z u hB]
  apply (((s.const_mul 2).const_add 1).const_mul (2 / 3)).congr'
  filter_upwards [k] with i hi using (magnetic_derivative (μ i) hm hi.1 hi.2 hB).symm

theorem magnetic_path {X : Type*} [TopologicalSpace X] (μ : X → Measure ℝ≥0)
    [∀ x, IsFiniteMeasure (μ x)] {S : Set X} (hm : 0 < m) (hB : B ≠ 0)
    (h : ∀ x ∈ S, 0 < (μ x).real univ ∧ (μ x).real univ < 1)
    (c : ∀ n, 0 < n → ContinuousOn (fun x => (orbital (μ x) n).E) S) :
    ContinuousOn (fun x => magneticG (μ x) B m) S := by
  intro x hx
  exact magnetic_limit μ (μ x) hm hB (h _ hx).1 (h _ hx).2
    ((show ∀ᶠ y in 𝓝[S] x, y ∈ S from self_mem_nhdsWithin).mono h) (fun _ hn => c _ hn _ hx)

end Zitter.BoundElectron
