/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundConeLower

/-!
# A convex reconstruction with two independently checkable error bounds
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Maximize the magnetic objective less a penalty for mismatch with the
observed probabilities. The input data need not have a density. -/
def countScores (m z : ℝ) (ν : Measure ℝ) : Set ℝ :=
  {g | ∃ n l j d, ConeDensity m n l j ∧ 0 ≤ d ∧
    (∀ r : ℝ, 0 ≤ r → |outside n r - ν.real (Ioi r)| ≤ d) ∧
    coneG l - (4 / root z - 2) * d = g}

variable {m z B g ε : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {W V : ℝ → ℝ} {a : Orbital}

theorem count_weak_duality (v : g ∈ countScores m z ν) (h : CumulativeWeight m z W) :
    g ≤ ∫ r in Ioi (0 : ℝ), W r ∂ν := by
  obtain ⟨n, l, j, d, q, p, k, rfl⟩ := v
  obtain ⟨μ, i, t, u⟩ := q.realize
  have w := h.error (μ := μ) (ν := ν) p (fun r hr => by rw [t r hr]; exact k r hr)
  rw [u] at w
  linarith only [(abs_le.mp w).2, q.weak_dual h.1]

omit [IsFiniteMeasure ν] in
theorem Fits.true_score (f : Fits m z V a) (hB : B ≠ 0) (p : 0 ≤ ε)
    (h : ∀ r : ℝ, 0 ≤ r → |(positions a).real (Ioi r) - ν.real (Ioi r)| ≤ ε) :
    readout m B V a.P a.Q - (4 / root z - 2) * ε ∈ countScores m z ν := by
  obtain ⟨l, j, q, b⟩ := f.cone_state hB
  exact ⟨_, _, _, _, q, p, fun r hr => by simpa only [f.positions_tail hr, outside] using h r hr,
    by rw [b]⟩

/-- The two independently computable optimizations meet at exact data.
For sample data both estimates lie within the stated error, and any
feasible pair gives a (possibly looser) numerical interval. -/
theorem Fits.count_sandwich (f : Fits m z V a) (hB : B ≠ 0) (p : 0 ≤ ε)
    (h : ∀ r : ℝ, 0 ≤ r → |(positions a).real (Ioi r) - ν.real (Ioi r)| ≤ ε) :
    let G := readout m B V a.P a.Q
    let b := (4 / root z - 2) * ε
    G - b ≤ sSup (countScores m z ν) ∧ sSup (countScores m z ν) ≤ cumulativeG m z ν ∧
      cumulativeG m z ν ≤ G + b := by
  have l := f.true_score hB p h
  have u := f.cumulative_error hB ν p h
  have t : BddAbove (countScores m z ν) :=
    ⟨_, fun _ v => count_weak_duality v f.cumulative⟩
  refine ⟨le_csSup t l, ?_, by linarith only [(abs_le.mp u).1]⟩
  unfold cumulativeG
  refine le_csInf ?_ ?_
  · exact ⟨_, _, f.cumulative, rfl⟩
  rintro _ ⟨W, w, rfl⟩
  exact csSup_le ⟨_, l⟩ (fun _ v => count_weak_duality v w)

theorem position_reconstruction (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hB : B ≠ 0) :
    let ν := positions (orbital μ m)
    IsGreatest (countScores m (μ.real univ) ν) (magneticG μ B m) ∧
      magneticG μ B m = cumulativeG m (μ.real univ) ν := by
  have f := orbital_spec μ hm hz hu
  have := f.positions_probability
  have k := f.true_score (ν := positions (orbital μ m)) hB (le_refl 0)
    (fun _ _ => by rw [sub_self, abs_zero])
  rw [mul_zero, sub_zero] at k
  refine ⟨⟨k, fun _ v => ?_⟩, (f.position_minimum hB).csInf_eq.symm⟩
  obtain ⟨W, i, e⟩ := (f.position_minimum hB).1
  exact (count_weak_duality v i).trans_eq e

end Zitter.BoundElectron
