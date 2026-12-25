/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTuneReading

/-!
# An exact test for energy and magnetism and a sharp inverse support bound
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z E B R g : ℝ}

/-- Complete energy-magnetic consistency test. For any subcritical coupling
and any energy in the open physical range, pick the unique electric shell
R by shell_calibration. A g reading is possible exactly on the stated
half-open interval. This is a statement about the static Dirac observables. -/
theorem energy_magnetic_range (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (p : 0 < R) (e : shellEnergy m z R = E) :
    (∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = z ∧
      (orbital μ m).E = E ∧ magneticG μ B m = g) ↔
    g ∈ Ioc (2 / 3 * (1 + 2 * (E / m))) (shellG m z B R) := by
  constructor
  · rintro ⟨μ, i, t, rfl, rfl⟩
    subst z
    exact ⟨energy_g_lower μ hm hB hz hu l, (shell_magnetic_ceiling μ hm hB hz hu
      (A := R.toNNReal) e.ge).1⟩
  rintro ⟨a, b⟩
  obtain ⟨H, _, w, v, x, y⟩ := tune_reading hm hB hz hu l p e a b
  exact ⟨endpoints z w H, inferInstance, endpoints_total v.1.le v.2 H, x, y⟩

/-- At the same charge, energy and magnetic reading, the two-shell
realization is exactly the unique one with smallest outer radius.
In fact the support conclusion only needs a lower bound on the energy and
an upper bound on g, so the same construction applies to one-sided data. -/
theorem inverse_support (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (p : 0 < R) (e : shellEnergy m z R = E)
    (k : g ∈ Ioc (2 / 3 * (1 + 2 * (E / m))) (shellG m z B R)) :
    ∃ H : ℝ≥0, R ≤ (H : ℝ) ∧ ∃ w ∈ Ioc 0 z,
      let ν := endpoints z w H
      ν.real univ = z ∧ (orbital ν m).E = E ∧ magneticG ν B m = g ∧
      (∀ᵐ r ∂ν, r ≤ H) ∧
      ∀ μ : Measure ℝ≥0, IsFiniteMeasure μ → μ.real univ = z →
        E ≤ (orbital μ m).E → magneticG μ B m ≤ g →
        ∀ S : ℝ≥0, (∀ᵐ r ∂μ, r ≤ S) → H ≤ S ∧ (H = S → μ = ν) := by
  obtain ⟨H, h, w, v, x, y⟩ := tune_reading hm hB hz hu l p e k.1 k.2
  refine ⟨H, h, w, v, endpoints_total v.1.le v.2 H, x, y, supported_endpoints z w le_rfl, ?_⟩
  intro μ _ t j b S s
  subst z
  rcases lt_or_ge H S with u|u
  · exact ⟨u.le, fun i => (u.ne i).elim⟩
  have a := support_magnetic μ hm hB hz hu (p.trans_le h) v.1.le v.2 (x.le.trans j)
    (s.mono fun _ q => q.trans u)
  have d := a.2.mp (le_antisymm a.1 (b.trans y.ge))
  rw [d] at s
  exact ⟨le_of_not_gt (fun q => endpoints_extend v.1 q s), fun _ => d⟩

end Zitter.BoundElectron
