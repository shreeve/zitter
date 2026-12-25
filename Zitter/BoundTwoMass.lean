/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTuneHeavy

/-!
# Exact two-mass test and the unique smallest supporting radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n z w B E Y R : ℝ} {H S : ℝ≥0} {μ ν : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- No density, moment or support assumption. Y and E are total
energies, including the respective rest energies n and m. -/
theorem two_mass_range (hm : 0 < m) (i : m < n) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (p : 0 < R) (e : shellEnergy m z R = E) :
    (∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = z ∧
      (orbital μ m).E = E ∧ (orbital μ n).E = Y) ↔
      E / m < Y / n ∧ Y ≤ shellEnergy n z R := by
  constructor
  · rintro ⟨μ, j, t, rfl, rfl⟩
    subst z
    have v : μ (Ioi 0) ≠ 0 := by
      intro x
      have f := orbital_spec μ hm hz hu
      exact l.ne (f.radial.energy_of_point f.regular f.pos f.energy f.bound f.source hz hu
        (shells_supported_zero μ x)).symm
    have k := fractional_increase μ hz hu v hm (hm.trans i) i
    rw [finiteShift, finiteShift, sub_lt_sub_iff_right] at k
    exact ⟨k, (shell_heavy μ hm i hz hu (H := R.toNNReal) e.symm).1⟩
  rintro ⟨a, b⟩
  obtain ⟨H, _, w, v, x, y⟩ := tune_heavy hm i hz hu l p e a b
  exact ⟨endpoints z w H, inferInstance, endpoints_total v.1.le v.2 H, x, y⟩

/-- The smallest possible outer radius is attained by a unique source.
This holds even with only a lower bound on light energy and an upper
bound on the increase in energy between masses. -/
theorem two_mass_support (hm : 0 < m) (i : m < n) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (p : 0 < R) (e : shellEnergy m z R = E)
    (a : E / m < Y / n) (b : Y ≤ shellEnergy n z R) :
    ∃ H : ℝ≥0, R ≤ (H : ℝ) ∧ ∃ w ∈ Ioc 0 z,
      let ν := endpoints z w H
      ν.real univ = z ∧ (orbital ν m).E = E ∧ (orbital ν n).E = Y ∧
      (∀ᵐ r ∂ν, r ≤ H) ∧
      ∀ μ : Measure ℝ≥0, IsFiniteMeasure μ → μ.real univ = z →
        E ≤ (orbital μ m).E → (orbital μ n).E - (orbital μ m).E ≤ Y - E →
        ∀ S : ℝ≥0, (∀ᵐ r ∂μ, r ≤ S) → H ≤ S ∧ (H = S → μ = ν) := by
  obtain ⟨H, h, w, v, x, y⟩ := tune_heavy hm i hz hu l p e a b
  have t := endpoints_total v.1.le v.2 H
  refine ⟨H, h, w, v, t, x, y, supported_endpoints z w le_rfl, ?_⟩
  intro μ _ d j k S s
  subst z
  rcases lt_or_ge H S with u|u
  · exact ⟨u.le, fun r => (u.ne r).elim⟩
  have o := endpoints_cross v.1.le v.2 (s.mono fun _ q => q.trans u)
  have r := o.increment hm i (by rwa [t]) (by rwa [t]) t.symm (x.le.trans j)
  have f := (r.2.mp (le_antisymm r.1 (by rwa [y, x]))).symm
  rw [f] at s
  exact ⟨le_of_not_gt (fun g => endpoints_extend v.1 g s), fun _ => f⟩

end Zitter.BoundElectron
