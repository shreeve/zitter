/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticRange

/-!
# The sharp inverse radius from a magnetic reading alone
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Magnetic calibration curve of an ideal electric shell. -/
def shellG (m z B R : ℝ) := magneticG (singleShell z R.toNNReal) B m

variable {m z B g : ℝ} {A : ℝ≥0}

theorem shellG_rises (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1) :
    StrictMonoOn (shellG m z B) (Ici 0) := by
  intro R hR S hS d
  have k := shell_rises hm hz hu hR hS d
  have i := single_total hz.le R.toNNReal
  have t := shell_magnetic_ceiling (singleShell z R.toNNReal) hm hB (by rwa [i])
    (by rwa [i]) (A := S.toNNReal) (by rw [i]; exact k.le)
  rw [i] at t
  exact t.1.lt_of_ne (fun e => k.ne (congrArg (fun μ => (orbital μ m).E) (t.2.mp e)))

theorem shellG_continuous (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1) :
    ContinuousOn (shellG m z B) (Ici 0) := by
  exact magnetic_path (fun R : ℝ => singleShell z R.toNNReal) hm hB
    (fun _ _ => by rw [single_total hz.le]; exact ⟨hz, hu⟩)
    (fun _ hn => shell_continuous hn hz hu)

theorem magnetic_calibration (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (l : diracG z < g) (u : g < 2) :
    ∃! R : ℝ, 0 < R ∧ shellG m z B R = g := by
  have v : m * root z < m * inferred g := by
    apply mul_lt_mul_of_pos_left _ hm
    unfold diracG at l
    unfold inferred
    linarith only [l]
  have a : m * inferred g < m := (mul_lt_of_lt_one_right hm (by
    unfold inferred; linarith only [u]))
  obtain ⟨S, ⟨p, i⟩, _⟩ := shell_calibration hm hz hu v a
  have f := shell_fit hm hz hu S
  have k := (energy_magnetism_size f.cartesian f.regular f.localized f.source f.pos
    f.energy f.bound hB).1
  unfold shellEnergy at i
  rw [i, mul_div_cancel_left₀ _ hm.ne', inferred] at k
  have q : g ≤ shellG m z B S := by unfold shellG magneticG; linarith only [k]
  have j : shellG m z B 0 < g := by
    rwa [shellG, Real.toNNReal_zero, point_magnetic hm hB hz hu]
  obtain ⟨R, h, b⟩ := intermediate_value_Icc p.le
    ((shellG_continuous hm hB hz hu).mono Icc_subset_Ici_self) (show
      g ∈ Icc (shellG m z B 0) (shellG m z B S) from ⟨j.le, q⟩)
  refine ⟨R, ⟨h.1.lt_of_ne ?_, b⟩, fun _ d =>
    (shellG_rises hm hB hz hu).injOn d.1.le h.1 (d.2.trans b.symm)⟩
  exact fun e => j.ne (e.symm ▸ b)

/-- Given one static g value strictly between its point and free limits,
the possible rms radii are precisely a closed half-line. The sharp lower
endpoint is obtained by matching the g of a single shell. -/
theorem inverse_magnetic_radius (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (l : diracG z < g) (u : g < 2) :
    ∃ R : ℝ, 0 < R ∧ shellG m z B R = g ∧
    ∀ A : ℝ≥0, 0 < (A : ℝ) →
      ((∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = z ∧
        Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ ∧
        (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) = z * (A : ℝ) ^ 2 ∧
        magneticG μ B m = g) ↔ R ≤ (A : ℝ)) := by
  obtain ⟨R, ⟨p, i⟩, _⟩ := magnetic_calibration hm hB hz hu l u
  refine ⟨R, p, i, fun A ha => ?_⟩
  rw [rms_magnetic_range hm hB hz hu ha, mem_Ioc, and_iff_right l]
  have k := (shellG_rises hm hB hz hu).le_iff_le p.le ha.le
  rw [i, shellG, Real.toNNReal_coe] at k
  exact k

end Zitter.BoundElectron
