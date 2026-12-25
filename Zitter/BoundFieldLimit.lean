/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFieldError
import Zitter.BoundMagneticLimit

/-!
# Pointwise electrostatic limits preserve both readings
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m Z B : ℝ} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- No support bound or rate of convergence near the origin. Even the
total charges may vary, within a common subcritical bound. -/
theorem field_limit (μ : ι → Measure ℝ≥0) [∀ i, IsFiniteMeasure (μ i)]
    (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (hm : 0 < m)
    (hz : 0 < ν.real univ) (j : ν.real univ ≤ Z) (hu : Z < 1)
    (k : ∀ᶠ i in l, 0 < (μ i).real univ ∧ (μ i).real univ ≤ Z)
    (p : ∀ r : ℝ, 0 < r → Tendsto (fun i => shells (μ i) r) l (𝓝 (shells ν r))) :
    Tendsto (fun i => (orbital (μ i) m).E) l (𝓝 (orbital ν m).E) := by
  have f := orbital_spec ν hm hz (j.trans_lt hu)
  have u := lawEnvelope_int hm (hz.trans_le j) hu
  let F := fun i => fieldError m Z (shells ν) (shells (μ i))
  have c : Tendsto (fun i => ∫ r in Ioi (0 : ℝ), F i r) l (𝓝 0) := by
    suffices h : Tendsto (fun i => ∫ r in Ioi (0 : ℝ), F i r) l
        (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) by simpa using h
    refine tendsto_integral_filter_of_dominated_convergence (l := l) (F := F) (f := fun _ => 0)
      _ ?_ ?_ (u.integrable.const_mul Z) ?_
    · filter_upwards [k] with i hi using
        (f.field_int (orbital_spec (μ i) hm hi.1 (hi.2.trans_lt hu))
          j hi.2 hu).aestronglyMeasurable
    · filter_upwards [k] with i hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have v := f.field_bound (orbital_spec (μ i) hm hi.1 (hi.2.trans_lt hu)) j hi.2 (mem_Ioi.mp hr)
      unfold F
      rw [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans v.1)]
      exact v.2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simpa only [F, fieldError, effective, sub_self, abs_zero, zero_mul] using
      ((((p _ hr).const_mul (-r)).sub_const (-r * shells ν r)).abs.mul_const (lawEnvelope m Z r))
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds c
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [k] with i hi
  rw [Real.dist_eq]
  exact f.field_stability (orbital_spec (μ i) hm hi.1 (hi.2.trans_lt hu)) j hi.2 hu

theorem reading_limit (μ : ι → Measure ℝ≥0) [∀ i, IsFiniteMeasure (μ i)]
    (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (hm : 0 < m) (hB : B ≠ 0)
    (hz : 0 < ν.real univ) (j : ν.real univ ≤ Z) (hu : Z < 1)
    (k : ∀ᶠ i in l, 0 < (μ i).real univ ∧ (μ i).real univ ≤ Z)
    (p : ∀ r : ℝ, 0 < r → Tendsto (fun i => shells (μ i) r) l (𝓝 (shells ν r))) :
    Tendsto (fun i => magneticG (μ i) B m) l (𝓝 (magneticG ν B m)) :=
  magnetic_limit μ ν hm hB hz (j.trans_lt hu)
    (k.mono fun _ h => ⟨h.1, h.2.trans_lt hu⟩)
    (fun _ hn => field_limit μ ν hn hz j hu k p)

theorem field_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (μ : X → Measure ℝ≥0) [∀ x, IsFiniteMeasure (μ x)] {S : Set X} (hm : 0 < m)
    (hz : 0 < Z) (hu : Z < 1) (h : ∀ x ∈ S, (μ x).real univ = Z)
    (p : ∀ r : ℝ, 0 < r → ContinuousOn (fun x => shells (μ x) r) S) :
    ContinuousOn (fun x => (orbital (μ x) m).E) S := by
  intro x hx
  exact field_limit μ (μ x) hm (by rwa [h x hx]) (h x hx).le hu
    ((show ∀ᶠ y in 𝓝[S] x, y ∈ S from self_mem_nhdsWithin).mono
      (fun y hy => ⟨by rwa [h y hy], (h y hy).le⟩)) (fun _ hr => p _ hr x hx)

end Zitter.BoundElectron
