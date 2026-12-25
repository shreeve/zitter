/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAcrossMass
import Zitter.BoundShells

/-!
# A density comparison that distinguishes two shape parameters
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {f g : ℝ → ℝ}

theorem shell_finite (i : IntegrableOn f (Ioi 0)) (p : ∀ r, 0 < r → 0 ≤ f r) :
    IsFiniteMeasure (shellMeasure f) :=
  ⟨by rw [shellMeasure_total i p]; exact ENNReal.ofReal_lt_top⟩

theorem shell_enclosed (i : IntegrableOn f (Ioi 0)) (p : ∀ r, 0 < r → 0 ≤ f r) (R : ℝ≥0) :
    (shellMeasure f).real (Iic R) = ∫ r in Ioc (0 : ℝ) R, f r := by
  let s := Real.toNNReal ⁻¹' Iic R
  have a : MeasurableSet s := measurableSet_Iic.preimage measurable_real_toNNReal
  have k : Ioi (0 : ℝ) ∩ s = Ioc (0 : ℝ) R := by
    ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc, s, mem_preimage, mem_Iic,
      Real.toNNReal_le_iff_le_coe]
  have j := i.mono_set (show Ioc (0 : ℝ) R ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have q : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) R)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using p r hr.1
  rw [measureReal_def, shellMeasure, Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
    withDensity_apply _ a, Measure.restrict_restrict a, inter_comm s, k,
    ← ofReal_integral_eq_lintegral_ofReal j q, ENNReal.toReal_ofReal (integral_nonneg_of_ae q)]

theorem shell_measure_eq (hf : Continuous f) (hg : Continuous g)
    (i : IntegrableOn f (Ioi 0)) (j : IntegrableOn g (Ioi 0))
    (p : ∀ r, 0 < r → 0 ≤ f r) (q : ∀ r, 0 < r → 0 ≤ g r)
    (e : shellMeasure f = shellMeasure g) : EqOn f g (Ioi 0) := by
  intro x hx
  have v := mem_Ioi.mp hx
  have a : (fun r => ∫ t in (0 : ℝ)..r, f t) =ᶠ[𝓝 x] fun r => ∫ t in (0 : ℝ)..r, g t := by
    filter_upwards [lt_mem_nhds v] with r hr
    have u := shell_enclosed i p r.toNNReal
    rw [e, shell_enclosed j q, Real.coe_toNNReal _ (mem_Ioi.mp hr).le] at u
    rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le, u]
  have u := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have w := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  exact u.unique (w.congr_of_eventuallyEq a)

/-- If the radii where f is smaller form an interval (possibly empty
or unbounded), the enclosed charges can switch order only once.
This criterion concerns the densities in dr, including the shell area. -/
theorem density_crossing (i : IntegrableOn f (Ioi 0)) (j : IntegrableOn g (Ioi 0))
    (p : ∀ r, 0 < r → 0 ≤ f r) (q : ∀ r, 0 < r → 0 ≤ g r)
    (e : (∫ r in Ioi (0 : ℝ), f r) = ∫ r in Ioi (0 : ℝ), g r)
    (h : ∀ x y z : ℝ, 0 < x → x ≤ y → y ≤ z → f x < g x → f z < g z → f y ≤ g y) :
    Crosses (shellMeasure f) (shellMeasure g) := by
  have := shell_finite i p
  have := shell_finite j q
  intro A C k l
  have u := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr l
  change (shellMeasure f).real (Iic A) < (shellMeasure g).real (Iic A) at u
  rw [shell_enclosed i p, shell_enclosed j q] at u
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (shellMeasure f).real (Iic C) ≤ (shellMeasure g).real (Iic C)
  rw [shell_enclosed i p, shell_enclosed j q]
  by_contra! v
  obtain ⟨x, hx, a⟩ : ∃ x ∈ Ioc (0 : ℝ) A, f x < g x := by
    by_contra! n
    exact u.not_ge (setIntegral_mono_on (j.mono_set Ioc_subset_Ioi_self)
      (i.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc n)
  have w := Ioi_subset_Ioi (NNReal.coe_nonneg C)
  obtain ⟨z, hz, b⟩ : ∃ z ∈ Ioi (C : ℝ), f z < g z := by
    by_contra! n
    have o := setIntegral_mono_on (j.mono_set w) (i.mono_set w) measurableSet_Ioi n
    rw [← Ioc_union_Ioi_eq_Ioi (NNReal.coe_nonneg C),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (i.mono_set Ioc_subset_Ioi_self) (i.mono_set w),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (j.mono_set Ioc_subset_Ioi_self) (j.mono_set w)] at e
    linarith only [o, v, e]
  have s : Ioc (A : ℝ) C ⊆ Ioi 0 :=
    Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (NNReal.coe_nonneg A))
  have o := setIntegral_mono_on (i.mono_set s) (j.mono_set s) measurableSet_Ioc
    (fun y hy => h x y z hx.1 (hx.2.trans hy.1.le) (hy.2.trans (mem_Ioi.mp hz).le) a b)
  rw [← Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg A) (show (A : ℝ) ≤ C from k),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (j.mono_set Ioc_subset_Ioi_self) (j.mono_set s),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (i.mono_set Ioc_subset_Ioi_self) (i.mono_set s)] at v
  linarith only [u, o, v]

end Zitter.BoundElectron
