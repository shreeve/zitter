/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSamePair

/-!
# An exact dichotomy for electron probes of the nuclear radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {A : ℝ≥0} {ε : ℝ}

theorem pair_shell_unique (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (h : ν.real univ = μ.real univ) (e : (orbital ν m).E = (orbital μ m).E)
    (g : magneticG ν B m = magneticG μ B m)
    {S : ℝ≥0} (v : μ = singleShell (μ.real univ) S) : ν = μ := by
  have j : singleShell (ν.real univ) S = μ := by rw [h]; exact v.symm
  have q := shell_magnetic_ceiling ν (A := S) hm hB (by rwa [h]) (by rwa [h])
    (by rw [j, e])
  rw [j] at q
  exact q.2.mp g

/-- At fixed electron mass and total nuclear charge, a single shell is
rigid. For every other positive spherical source with finite second moment
and EVERY larger rms radius A, alternatives of exactly this radius agree
in E and static g. They can be made as close as desired in the charge
measure and in the full electron wave, uniformly for all position counts.
If the original nuclear source has a hard edge so can the alternatives.
The construction requires no common bound on where that edge is. -/
theorem radius_dichotomy (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (a : nuclearSecond μ < μ.real univ * (A : ℝ) ^ 2) (p : 0 < ε) :
    (∀ S, μ ≠ singleShell (μ.real univ) S) ↔
      ∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ ν.real univ = μ.real univ ∧
        (orbital ν m).E = (orbital μ m).E ∧
        (∀ B : ℝ, B ≠ 0 → magneticG ν B m = magneticG μ B m) ∧
        Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) ν ∧ nuclearSecond ν = μ.real univ * (A : ℝ) ^ 2 ∧
        (∀ s, MeasurableSet s → |ν.real s - μ.real s| ≤ ε) ∧
        (∀ᶠ R : ℝ≥0 in atTop, ν.real (Ioi R) ≤ μ.real (Ioi R)) ∧
        let P := spinor (orbital μ m).P (orbital μ m).Q spinUp
        let Q := spinor (orbital ν m).P (orbital ν m).Q spinUp
        1 - ε < waveFidelity P Q ∧
        ∀ s : Set Position, MeasurableSet s → |chance P s - chance Q s| < ε := by
  constructor
  · intro d
    have h (t : ℝ) (ht : 0 < t) := same_pair_larger μ hm one_ne_zero hz hu i a d ht
    choose! ν b using h
    have f := orbital_spec μ hm hz hu
    let ψ := fun t => orbital (ν t) m
    let U := fun t => shells (ν t)
    have w : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Fits m (μ.real univ) (U t) (ψ t) ∧ (ψ t).E = (orbital μ m).E ∧
          0 ≤ t ∧ ∀ s, 0 < s → |U t s - shells μ s| ≤ t / s := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨j, k, e, _, _, _, q, _⟩ := b _ ht
      have g := orbital_spec (ν t) hm (by rwa [k]) (by rwa [k])
      rw [k] at g
      exact ⟨g, e, (mem_Ioi.mp ht).le, fun s hs => q.field hs⟩
    have x := f.source_fidelity (β := id) (tendsto_id.mono_left nhdsWithin_le_nhds) w
    obtain ⟨t, ht, t', u, v⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)).and
        ((x.1.eventually (lt_mem_nhds (sub_lt_self 1 p))).and (x.2 ε p)))).exists
    obtain ⟨j, k, e, g, l, n, q, y⟩ := b t ht
    refine ⟨ν t, j, k, e, ?_, l, n, fun _ hs => (q.region hs).trans t'.le, y, u, v⟩
    intro B hB
    have s {D : ℝ} (h : D ≠ 0) := magnetic_derivative (ν t) hm (by rwa [k]) (by rwa [k]) h
    have r {D : ℝ} (h : D ≠ 0) := magnetic_derivative μ hm hz hu h
    rw [s one_ne_zero, r one_ne_zero] at g
    rw [s hB, r hB]
    exact g
  rintro ⟨ν, j, k, e, g, _, n, _⟩ S h
  have u := pair_shell_unique μ ν hm one_ne_zero hz hu k e (g _ one_ne_zero) h
  rw [u] at n
  exact a.ne n

end Zitter.BoundElectron
