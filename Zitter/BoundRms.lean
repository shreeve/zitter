/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSupport

/-!
# No positive lower bound from the rms charge radius alone
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z w t c ε : ℝ} {H : ℝ≥0} {V W : ℝ → ℝ} {a b : Orbital}

/-- Comparison for potentials that differ by at most an additive constant.
This works even when the total charges differ. -/
theorem Fits.offset_order (f : Fits m z V a) (g : Fits m t W b)
    (v : ∀ r, 0 < r → W r - V r ≤ c) :
    b.E - a.E ≤ c ∧ (b.E - a.E = c → ∀ r, 0 < r → W r - V r = c) := by
  suffices h : c ≤ b.E - a.E → b.E - a.E = c ∧ ∀ r, 0 < r → W r - V r = c by
    exact ⟨le_of_not_gt (fun k => k.ne (h k.le).1.symm), fun e => (h e.ge).2⟩
  intro i
  have l := (g.regular.leftP.mul f.regular.leftQ).sub (g.regular.leftQ.mul f.regular.leftP)
  have j := (g.regular.rightP.mul f.regular.rightQ).sub (g.regular.rightQ.mul f.regular.rightP)
  have p (r : ℝ) (hr : 0 < r) : 0 < b.P r * a.P r + b.Q r * a.Q r :=
    g.pair_pos f hr
  have d := vanish_of_decreasing (by simpa using l) (by simpa using j)
    (fun r hr => g.radial.wronskian f.radial (r := r) hr)
    (fun r hr => mul_nonpos_of_nonpos_of_nonneg (by linarith only [v r hr, i]) (p r hr).le)
  have k (r : ℝ) (hr : 0 < r) := (mul_eq_zero.mp (d r hr).2).resolve_right (p r hr).ne'
  exact ⟨by linarith only [k 1 one_pos, i, v 1 one_pos],
    fun r hr => by linarith only [k r hr, i, v r hr]⟩

theorem Fits.potential_order (f : Fits m z V a) (g : Fits m t W b)
    (v : ∀ r, 0 < r → V r ≤ W r) : a.E ≤ b.E := by
  exact sub_nonpos.mp (g.offset_order f (fun r hr => sub_nonpos.mpr (v r hr))).1

theorem endpoints_energy (hm : 0 < m) (p : 0 < w) (q : w < z) (hu : z < 1) (H : ℝ≥0) :
    (orbital (endpoints z w H) m).E ≤ m * root (z - w) := by
  have x := sub_pos.mpr q
  have y : z - w < 1 := by linarith
  have f := orbital_spec (endpoints z w H) hm (by rw [endpoints_total p.le q.le]; linarith)
    (by rwa [endpoints_total p.le q.le])
  have g := orbital_spec (singleShell (z - w) 0) hm (by rwa [single_total x.le])
    (by rwa [single_total x.le])
  rw [← g.radial.energy_of_point g.regular g.pos g.energy g.bound g.source x y (shells_atom _ x)]
  apply f.potential_order g
  intro r hr
  rw [shells, shells, endpoints_eval p.le q.le, single_eval x.le]
  have t := mul_nonneg p.le (inv_nonneg.mpr (hr.trans_le (le_max_left r (H : ℝ))).le)
  linarith only [t]

theorem orbital_strict (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (h : μ (Ioi 0) ≠ 0) :
    0 < finiteShift μ m := by
  have f := orbital_spec μ hm hz hu
  have k := (shell_rigidity μ).not.mpr h
  have i := f.radial.strict_floor f.regular hm hz hu f.above f.bounds (by
    by_contra! e
    exact k ⟨_, fun r hr => e r hr⟩)
  exact sub_pos.mpr ((lt_div_iff₀ hm).mpr (by rwa [mul_comm]))

/-- Exact rms radius A, yet an arbitrarily small positive fractional energy
shift. The charge on the remote shell tends to zero as its radius grows.
This is an obstruction over all positive measures, not a realistic nuclear fit. -/
theorem rms_alone (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (A : ℝ) (ha : 0 < A)
    (hε : 0 < ε) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = z ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ ∧
      (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) = z * A ^ 2 ∧
      0 < finiteShift μ m ∧ finiteShift μ m < ε := by
  have c : Continuous (fun w => root (z - w)) := by unfold root; fun_prop
  have j : ∀ᶠ w in 𝓝[>] 0, root (z - w) < root z + ε :=
    c.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hε))
  have a : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w := self_mem_nhdsWithin
  have b : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < z := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)
  obtain ⟨w, p, q, i⟩ := (a.and (b.and j)).exists
  let H : ℝ≥0 := ⟨A * √(z / w), by positivity⟩
  let μ := endpoints z w H
  have e := endpoints_total p.le q.le H
  have h : μ (Ioi 0) ≠ 0 := by
    have t : (0 : ℝ≥0) < H := by change 0 < A * √(z / w); positivity
    simp [μ, endpoints, singleShell, measurableSet_Ioi, t, p]
  refine ⟨μ, inferInstance, e, endpoints_int _ _ _ _, ?_,
    orbital_strict μ hm (by rwa [e]) (by rwa [e]) h, ?_⟩
  · rw [endpoints_square p.le q.le]
    change w * (A * √(z / w)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  · rw [finiteShift, e]
    have v := endpoints_energy hm p q hu H
    have l : (orbital μ m).E / m ≤ root (z - w) := (div_le_iff₀ hm).mpr
      (v.trans_eq (mul_comm _ _))
    linarith only [l, i]

end Zitter.BoundElectron
