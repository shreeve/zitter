/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticLimit

/-!
# Realizing the full interval of magnetic readings at fixed rms charge radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B g w : ℝ} {A : ℝ≥0}

theorem point_magnetic (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1) :
    magneticG (singleShell z 0) B m = diracG z := by
  have u := single_total hz.le 0
  have f := orbital_spec (singleShell z 0) hm (by rwa [u]) (by rwa [u])
  exact f.radial.point_readout f.regular f.source f.pos f.energy f.bound hz hu (shells_atom z hz) hB

theorem endpoints_magnetic (hm : 0 < m) (hB : B ≠ 0) (p : 0 < w) (q : w < z)
    (hu : z < 1) (H : ℝ≥0) :
    magneticG (endpoints z w H) B m ≤ diracG (z - w) := by
  have a := sub_pos.mpr q
  have b : z - w < 1 := by linarith
  rw [← point_magnetic hm hB a b]
  have i := endpoints_total p.le q.le H
  have j := single_total a.le 0
  exact (enclosed_magnetic _ _ hm hB (by rw [i]; linarith) (by rwa [i])
    (by rwa [j]) (by rwa [j]) (fun A => by
      rw [endpoints, add_apply]
      exact le_self_add)).1

theorem low_magnetic (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (ha : 0 < (A : ℝ)) (hg : diracG z < g) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = z ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ ∧
      (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) = z * (A : ℝ) ^ 2 ∧ magneticG μ B m < g := by
  have c : Continuous (fun w => diracG (z - w)) := by unfold diracG root; fun_prop
  have j : ∀ᶠ w in 𝓝[>] 0, diracG (z - w) < g :=
    c.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hg))
  have a : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w := self_mem_nhdsWithin
  have b : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < z := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)
  obtain ⟨w, p, q, i⟩ := (a.and (b.and j)).exists
  let H : ℝ≥0 := ⟨(A : ℝ) * √(z / w), by positivity⟩
  refine ⟨endpoints z w H, inferInstance, endpoints_total p.le q.le H, endpoints_int _ _ _ _,
    ?_, (endpoints_magnetic hm hB p q hu H).trans_lt i⟩
  rw [endpoints_square p.le q.le]
  change w * ((A : ℝ) * √(z / w)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- All and only the possible g values. The electric moments, total charge
and the magnetic readout refer to the same source. -/
theorem rms_magnetic_range (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (ha : 0 < (A : ℝ)) :
    (∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = z ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ ∧
      (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) = z * (A : ℝ) ^ 2 ∧ magneticG μ B m = g)
    ↔ g ∈ Ioc (diracG z) (magneticG (singleShell z A) B m) := by
  constructor
  · rintro ⟨μ, i, t, j, r, rfl⟩
    subst z
    have p := second_positive μ (by rw [r]; positivity)
    have f := orbital_spec μ hm hz hu
    have h := one_probe_probability μ hz hu hm f.above hB f.cartesian f.regular f.pos
    exact ⟨h.2.1.lt_of_ne (h.2.2.2.1.not.mpr p),
      (sharp_magnetic_ceiling μ hm hB hz hu ha j r.le).1⟩
  rintro ⟨l, u⟩
  obtain ⟨μ, i, t, j, r, w⟩ := low_magnetic hm hB hz hu ha l
  have v := single_total hz.le A
  have c := magnetic_path (blend μ (singleShell z A)) (S := Icc 0 1) hm hB
    (fun _ hs => by rw [blend_total hs t v]; exact ⟨hz, hu⟩)
    (fun _ hn => blend_continuous hn hz hu t v)
  obtain ⟨s, hs, b⟩ := intermediate_value_Icc zero_le_one c (show
    g ∈ Icc (magneticG (blend μ (singleShell z A) 0) B m)
      (magneticG (blend μ (singleShell z A) 1) B m) by
        simpa [blend] using (show g ∈ Icc (magneticG μ B m) (magneticG (singleShell z A) B m)
          from ⟨w.le, u⟩))
  have x := blend_eval hs j (single_int z A _)
  refine ⟨blend μ (singleShell z A) s, inferInstance, blend_total hs t v, x.1, ?_, b⟩
  rw [x.2, r, single_eval hz.le]
  ring

end Zitter.BoundElectron
