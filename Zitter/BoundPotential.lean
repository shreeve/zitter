/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMixed

/-!
# Stability of the 1s level in a weighted potential norm
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z c w : ℝ} {V W : ℝ → ℝ} {a b : Orbital}

/-- An energy error bar from a one-sided majorant of the potential error.
The coefficient of the Coulomb part is the point-state mean inverse radius. -/
theorem Fits.energy_majorant (f : Fits m z V a) (g : Fits m z W b)
    (p : 0 ≤ w) (v : ∀ r, 0 < r → W r - V r ≤ c + w / r) :
    b.E - a.E ≤ c + m * z / root z * w := by
  by_contra! h
  have y := root_pos f.charge f.subcritical
  let k := w / (2 * root z)
  have i : 0 ≤ k := by unfold k; positivity
  let F := fun r => a.P r * b.Q r - a.Q r * b.P r + k * mixed a b r
  let D := fun r => (b.E - a.E + V r - W r) * mixed a b r + k * deriv (mixed a b) r
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt F (D r) r :=
    (f.radial.wronskian g.radial hr).fun_add ((f.mixed_log g hr).1.const_mul k)
  have n (r : ℝ) (hr : 0 < r) : 0 < D r := by
    have e : k * (2 * (root z / r - m * z) * mixed a b r) =
        (w / r - m * z / root z * w) * mixed a b r := by
      unfold k
      field_simp
    have j := mul_le_mul_of_nonneg_left (f.mixed_log g hr).2 i
    rw [e] at j
    have u : 0 < b.E - a.E + V r - W r + (w / r - m * z / root z * w) := by
      linarith only [v _ hr, h]
    unfold D
    linarith only [j, mul_pos u (f.pair_pos g hr)]
  have l : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have s := f.regular
    have t := g.regular
    simpa [F, mixed] using ((s.leftP.mul t.leftQ).sub (s.leftQ.mul t.leftP)).add
      (((s.leftP.mul t.leftP).add (s.leftQ.mul t.leftQ)).const_mul k)
  have j : Tendsto F atTop (𝓝 0) := by
    have s := f.regular
    have t := g.regular
    simpa [F, mixed] using ((s.rightP.mul t.rightQ).sub (s.rightQ.mul t.rightP)).add
      (((s.rightP.mul t.rightP).add (s.rightQ.mul t.rightQ)).const_mul k)
  have u : 0 ≤ -F 1 := from_right (H := fun r => -F r) one_pos (by simpa using j.neg)
    (fun _ hr => (d _ hr).neg) (fun _ hr => neg_nonpos.mpr (n _ (one_pos.trans_le hr)).le)
  have o : IsLocalMin F 1 := by
    filter_upwards [lt_mem_nhds one_pos] with r hr
    exact (neg_nonneg.mp u).trans (from_left hr l d (fun _ hs _ => (n _ hs).le))
  exact (n _ one_pos).ne' (o.hasDerivAt_eq_zero (d _ one_pos))

theorem potential_stability (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (e : ν.real univ = μ.real univ) (p : 0 ≤ w)
    (v : ∀ r, 0 < r → |shells ν r - shells μ r| ≤ c + w / r) :
    |(orbital ν m).E - (orbital μ m).E| ≤ c + m * μ.real univ / root (μ.real univ) * w := by
  have f := orbital_spec μ hm hz hu
  have g := orbital_spec ν hm (by rwa [e]) (by rwa [e])
  rw [e] at g
  refine abs_le.mpr ⟨?_, f.energy_majorant g p (fun r hr => (abs_le.mp (v r hr)).2)⟩
  have j := g.energy_majorant f (c := c) p (fun r hr => by
    linarith only [(abs_le.mp (v r hr)).1])
  linarith only [j]

end Zitter.BoundElectron
