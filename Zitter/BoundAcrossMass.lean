/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRadiusDichotomy
import Zitter.BoundCrossingOrder

/-!
# At most one crossing of two energy curves in the lepton mass
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {n : ℝ}

/-- A derivative condition is needed only where the difference is nonpositive. -/
theorem falling_after {D : ℝ → ℝ} (hm : 0 < m) (i : m < n)
    (p : D m ≤ 0) (f : ∀ x, 0 < x → DifferentiableAt ℝ D x)
    (a : ∀ x, 0 < x → D x ≤ 0 → deriv D x < 0) : D n < D m := by
  by_contra! h
  have c : ContinuousOn D (Icc m n) :=
    fun x hx => (f _ (hm.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, k, b⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr i.le) c
  have q : D x ≤ D m := b (left_mem_Icc.mpr i.le)
  obtain ⟨y, hy, j, u⟩ : ∃ y ∈ Ico m n, D y ≤ 0 ∧ IsMinOn D (Icc m n) y := by
    rcases k.2.eq_or_lt with e|e
    · exact ⟨m, ⟨le_rfl, i⟩, p, fun r hr => h.trans (e ▸ b hr)⟩
    exact ⟨x, ⟨k.1, e⟩, q.trans p, b⟩
  have v := hm.trans_le hy.1
  have w := (hasDerivAt_iff_tendsto_slope_left_right.mp (f y v).hasDerivAt).2
  apply (a y v j).not_ge
  apply ge_of_tendsto w
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy.2)] with r r₁ r₂
  have t := mem_Ioi.mp r₁
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (u ⟨hy.1.trans t.le, (mem_Iio.mp r₂).le⟩))
    (sub_nonneg.mpr t.le)

/-- At fixed physical charge profiles, if the first energy is already
no greater, the difference strictly decreases at all larger lepton masses.
The sources may even have different total charges. -/
theorem Crosses.heavier (o : Crosses μ ν) (hm : 0 < m) (i : m < n)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hy : 0 < ν.real univ) (hv : ν.real univ < 1) (d : μ ≠ ν)
    (a : (orbital μ m).E ≤ (orbital ν m).E) :
    (orbital μ n).E - (orbital ν n).E < (orbital μ m).E - (orbital ν m).E := by
  refine falling_after (D := fun x => (orbital μ x).E - (orbital ν x).E)
    hm i (sub_nonpos.mpr a) (fun x hx => ((mass_derivative μ hx hz hu).sub
      (mass_derivative ν hx hy hv)).differentiableAt) ?_
  intro x hx h
  have g := o.magnetic hx one_ne_zero hz hu hy hv (sub_nonpos.mp h)
  have l := g.1.lt_of_ne (g.2.not.mpr d)
  rw [magnetic_derivative μ hx hz hu one_ne_zero,
      magnetic_derivative ν hx hy hv one_ne_zero] at l
  rw [deriv_fun_sub (mass_derivative μ hx hz hu).differentiableAt
    (mass_derivative ν hx hy hv).differentiableAt]
  linarith only [l]

theorem Crosses.two_masses (o : Crosses μ ν) (hm : 0 < m) (i : m < n)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hy : 0 < ν.real univ) (hv : ν.real univ < 1)
    (a : (orbital μ m).E = (orbital ν m).E)
    (b : (orbital μ n).E = (orbital ν n).E) : μ = ν := by
  by_contra d
  linarith only [a, b, o.heavier hm i hz hu hy hv d a.le]

end Zitter.BoundElectron
