/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFar

/-!
# Perturbing only a small fraction of a source
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

/-- Total-variation tolerance in charge units. All measurable tests with
values in [0,1] are allowed, including indicators of individual shells. -/
def ChargeError (μ ν : Measure ℝ≥0) (ε : ℝ) : Prop :=
  ∀ F : ℝ≥0 → ℝ, Measurable F → (∀ r, F r ∈ Icc (0 : ℝ) 1) →
    |(∫ r, F r ∂ν) - ∫ r, F r ∂μ| ≤ ε

variable {ε δ : ℝ} {F : ℝ≥0 → ℝ}

theorem charge_test (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (c : Measurable F) (j : ∀ r, F r ∈ Icc (0 : ℝ) 1) :
    Integrable F μ ∧ (∫ r, F r ∂μ) ∈ Icc 0 (μ.real univ) := by
  have i : Integrable F μ := (integrable_const (1 : ℝ)).mono' c.aestronglyMeasurable
    (Eventually.of_forall fun r => by rw [Real.norm_of_nonneg (j r).1]; exact (j r).2)
  refine ⟨i, integral_nonneg (fun r => (j r).1), ?_⟩
  simpa using integral_mono i (integrable_const (1 : ℝ)) (fun r => (j r).2)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem ChargeError.region (a : ChargeError μ ν ε) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    |ν.real s - μ.real s| ≤ ε := by
  have t := a (s.indicator (fun _ => 1)) (measurable_const.indicator hs) (fun r => by
    by_cases h : r ∈ s <;> simp [h])
  simpa only [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] using t

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem ChargeError.field (a : ChargeError μ ν ε) {r : ℝ} (hr : 0 < r) :
    |shells ν r - shells μ r| ≤ ε / r := by
  let F := fun x : ℝ≥0 => r * (max r (x : ℝ))⁻¹
  have k : Measurable F := by unfold F; fun_prop
  have i := a F k (by
    intro x
    have u := hr.trans_le (le_max_left r (x : ℝ))
    unfold F
    rw [← div_eq_mul_inv]
    exact ⟨div_nonneg hr.le u.le, (div_le_one u).mpr (le_max_left _ _)⟩)
  unfold F at i
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hr] at i
  rw [shells, shells, neg_sub_neg, abs_sub_comm, le_div_iff₀ hr, mul_comm]
  exact i

theorem charge_opposites {r : ℝ≥0} (h : 0 < r) (u : ε < 1) :
    ¬ ChargeError (singleShell 1 0) (singleShell 1 r) ε := by
  intro t
  have i := t.region (measurableSet_singleton 0)
  exact u.not_ge (by simpa [singleShell, measureReal_def, h.ne'] using i)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω] in
theorem ChargeError.trans (a : ChargeError μ ν ε) (b : ChargeError ν ω δ) :
    ChargeError μ ω (ε + δ) := by
  intro F c j
  rw [add_comm]
  exact (abs_sub_le _ (∫ r, F r ∂ν) _).trans (add_le_add (b F c j) (a F c j))

theorem charge_blend (i : t ∈ Icc (0 : ℝ) 1) (h : μ.real univ = z)
    (k : ν.real univ = z) : ChargeError μ (blend μ ν t) (z * t) := by
  intro F c j
  have a := charge_test μ c j
  have b := charge_test ν c j
  have v : |(∫ r, F r ∂ν) - ∫ r, F r ∂μ| ≤ z :=
    abs_le.mpr ⟨by linarith only [b.2.1, a.2.2, h], by linarith only [a.2.1, b.2.2, k]⟩
  rw [(blend_eval i a.1 b.1).2, show (1 - t) * (∫ r, F r ∂μ) +
    t * (∫ r, F r ∂ν) - (∫ r, F r ∂μ) = ((∫ r, F r ∂ν) - ∫ r, F r ∂μ) * t by ring,
    abs_mul, abs_of_nonneg i.1]
  exact mul_le_mul_of_nonneg_right v i.1

omit [IsFiniteMeasure μ] in
theorem ChargeError.blend (a : ChargeError μ ν ε) (b : ChargeError μ ω ε)
    (i : t ∈ Icc (0 : ℝ) 1) : ChargeError μ (blend ν ω t) ε := by
  intro F c j
  rw [(blend_eval i (charge_test ν c j).1 (charge_test ω c j).1).2]
  have x := abs_le.mp (a F c j)
  have y := abs_le.mp (b F c j)
  have p := sub_nonneg.mpr i.2
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left x.1 p, mul_le_mul_of_nonneg_left y.1 i.1]
  linarith only [mul_le_mul_of_nonneg_left x.2 p, mul_le_mul_of_nonneg_left y.2 i.1]

end Zitter.BoundElectron
