/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundEquality

/-!
# A positive shell measure realizing the diffuse family
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal ENNReal

/-- A radial density (including the shell area), regarded as a measure on radii. -/
def shellMeasure (n : ℝ → ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (n t))).map Real.toNNReal

variable {V N n : ℝ → ℝ} {r a : ℝ}

theorem shellMeasure_total (i : IntegrableOn n (Ioi 0))
    (p : ∀ t, 0 < t → 0 ≤ n t) :
    shellMeasure n univ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), n t) := by
  have le : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using p t ht
  rw [shellMeasure, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ofReal_integral_eq_lintegral_ofReal i le]

theorem shellMeasure_value (c : Measurable n) (p : ∀ t, 0 < t → 0 ≤ n t)
    (r : ℝ) :
    shells (shellMeasure n) r = -(∫ t in Ioi (0 : ℝ), n t / max r t) := by
  have u : Measurable (fun t : ℝ≥0 => (max r (t : ℝ))⁻¹) := by fun_prop
  rw [shells, shellMeasure, integral_map measurable_real_toNNReal.aemeasurable
    u.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply congrArg Neg.neg
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [Real.coe_toNNReal _ (mem_Ioi.mp ht).le,
    ENNReal.toReal_ofReal (p t ht), smul_eq_mul, div_eq_mul_inv]

/-- Reconstruct the electric potential by superposing spherical shells.
On the inner interval the kernel is 1/r, and on the outer interval
the primitive of n(t)/t is V(t) + N(t)/t. -/
theorem shell_reconstruction (c : Continuous n)
    (e : ∀ t, HasDerivAt N (n t) t) (p : ∀ t, 0 < t → 0 ≤ n t)
    (v : ∀ t, 0 < t → HasDerivAt V (N t / t ^ 2) t)
    (z : N 0 = 0) (m : Tendsto N atTop (𝓝 a)) (l : Tendsto V atTop (𝓝 0)) :
    shellMeasure n univ = ENNReal.ofReal a ∧ EqOn (shells (shellMeasure n)) V (Ioi 0) := by
  have i := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun t _ => e t) p m
  have w := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun t _ => e t) p m
  rw [z, sub_zero] at w
  refine ⟨by rw [shellMeasure_total i p, w], ?_⟩
  intro r hr
  change 0 < r at hr
  have e₁ (t : ℝ) (ht : t ∈ Ici r) : HasDerivAt (fun x => V x + N x / x) (n t / t) t := by
    have h := hr.trans_le ht
    refine ((v t h).add ((e t).fun_div (hasDerivAt_id' t) h.ne')).congr_deriv ?_
    field_simp
    ring
  have p₁ (t : ℝ) (ht : t ∈ Ioi r) : 0 ≤ n t / t :=
    div_nonneg (p t (hr.trans ht)) (hr.trans ht).le
  have l₁ : Tendsto (fun x => V x + N x / x) atTop (𝓝 0) := by
    simpa only [id_eq, add_zero] using l.add (m.div_atTop tendsto_id)
  have i₁ := integrableOn_Ioi_deriv_of_nonneg' e₁ p₁ l₁
  have j₁ := integral_Ioi_of_hasDerivAt_of_nonneg' e₁ p₁ l₁
  have i₀ : IntegrableOn (fun t => n t / r) (Ioc 0 r) :=
    (i.mono_set Ioc_subset_Ioi_self).integrable.div_const r
  have j₀ : (∫ t in Ioc 0 r, n t / r) = N r / r := by
    rw [integral_div, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e t)
        (c.intervalIntegrable _ _), z, sub_zero]
  have a₀ : EqOn (fun t => n t / max r t) (fun t => n t / r) (Ioc 0 r) :=
    fun t ht => by simp only [max_eq_left ht.2]
  have a₁ : EqOn (fun t => n t / max r t) (fun t => n t / t) (Ioi r) :=
    fun t ht => by simp only [max_eq_right (mem_Ioi.mp ht).le]
  rw [shellMeasure_value c.measurable p r, ← Ioc_union_Ioi_eq_Ioi hr.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (i₀.congr_fun a₀.symm measurableSet_Ioc) (i₁.congr_fun a₁.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc a₀, setIntegral_congr_fun measurableSet_Ioi a₁,
    j₀, j₁]
  ring

end Zitter.BoundElectron
