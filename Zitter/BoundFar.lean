/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundEdgeLimit

/-!
# Setting the nuclear second moment with a distant shell
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

/-- Unnormalized second moment. Use with the finite moment hypothesis. -/
def nuclearSecond (μ : Measure ℝ≥0) := ∫ r : ℝ≥0, (r : ℝ) ^ 2 ∂μ

theorem second_nonnegative (μ : Measure ℝ≥0) : 0 ≤ nuclearSecond μ :=
  integral_nonneg fun _ => sq_nonneg _

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem blend_second (i : t ∈ Icc (0 : ℝ) 1)
    (a : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (b : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) ν) :
    Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) (blend μ ν t) ∧
      nuclearSecond (blend μ ν t) = (1 - t) * nuclearSecond μ + t * nuclearSecond ν :=
  blend_eval i a b

/-- Destination of a fraction t of the total charge, to obtain moment M. -/
def farRadius (μ : Measure ℝ≥0) (M t : ℝ) :=
  √((M - (1 - t) * nuclearSecond μ) / (t * μ.real univ))

def farSource (μ : Measure ℝ≥0) (M t : ℝ) :=
  blend μ (singleShell (μ.real univ) (farRadius μ M t).toNNReal) t

instance far_finite (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (M t : ℝ) :
    IsFiniteMeasure (farSource μ M t) := by unfold farSource; infer_instance

variable {M R : ℝ}

theorem far_total (h : μ.real univ = z) (i : t ∈ Icc (0 : ℝ) 1) :
    (farSource μ M t).real univ = z :=
  blend_total i h ((single_total measureReal_nonneg _).trans h)

omit [IsFiniteMeasure μ] in
theorem far_square (p : 0 < μ.real univ) (h : nuclearSecond μ < M) (i : 0 < t) :
    t * μ.real univ * farRadius μ M t ^ 2 = M - (1 - t) * nuclearSecond μ := by
  have v : 0 < M - (1 - t) * nuclearSecond μ := by
    linarith only [h, mul_nonneg i.le (second_nonnegative μ)]
  rw [farRadius, Real.sq_sqrt (by positivity)]
  field_simp

omit [IsFiniteMeasure μ] in
theorem far_second (p : 0 < μ.real univ) (h : nuclearSecond μ < M)
    (a : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ) (i : t ∈ Ioc (0 : ℝ) 1) :
    Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) (farSource μ M t) ∧
      nuclearSecond (farSource μ M t) = M := by
  obtain ⟨b, k⟩ := blend_second (Ioc_subset_Icc_self i) a
    (single_int (μ.real univ) (farRadius μ M t).toNNReal _)
  refine ⟨b, k.trans ?_⟩
  have q : 0 ≤ farRadius μ M t := Real.sqrt_nonneg _
  rw [show nuclearSecond (singleShell (μ.real univ) (farRadius μ M t).toNNReal) =
    μ.real univ * farRadius μ M t ^ 2 by
      rw [nuclearSecond, single_eval p.le, Real.coe_toNNReal _ q]]
  linarith only [far_square p h i.1]

omit [IsFiniteMeasure μ] in
theorem far_eventually (p : 0 < μ.real univ) (h : nuclearSecond μ < M) (k : 0 < R) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), R < farRadius μ M t := by
  have c : 0 < (M - nuclearSecond μ) / (μ.real univ * R ^ 2) :=
    div_pos (sub_pos.mpr h) (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds c)] with t i j
  have a := mem_Ioi.mp i
  have b : t * (μ.real univ * R ^ 2) < M - nuclearSecond μ :=
    (lt_div_iff₀ (show 0 < μ.real univ * R ^ 2 by positivity)).mp (mem_Iio.mp j)
  have u : R ^ 2 < farRadius μ M t ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (mul_pos a p).le
    rw [far_square p h a]
    linarith only [b, mul_nonneg a.le (second_nonnegative μ)]
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) u

theorem far_increase (hm : 0 < m) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (h : nuclearSecond μ < M) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (orbital μ m).E < (orbital (farSource μ M t) m).E := by
  have a := sub_pos.mpr (orbital_spec μ hm hz hu).bound
  have u := far_eventually hz h (div_pos hz a)
  filter_upwards [self_mem_nhdsWithin, u, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t i j k
  have r := (div_pos hz a).trans j
  have d : (orbital μ m).E < shellEnergy m (μ.real univ) (farRadius μ M t) := by
    refine lt_of_lt_of_le ?_ (shell_shallow hm hz hu r)
    have y := (div_lt_iff₀ r).mpr (by linarith only [(div_lt_iff₀ a).mp j] :
      μ.real univ < (m - (orbital μ m).E) * farRadius μ M t)
    linarith only [y]
  exact lt_of_lt_of_le (b := (1 - t) * (orbital μ m).E +
      t * shellEnergy m (μ.real univ) (farRadius μ M t))
    (by linarith only [mul_lt_mul_of_pos_left d (mem_Ioi.mp i)])
    (blend_concave hm hz hu rfl (single_total hz.le _) ⟨(mem_Ioi.mp i).le, (mem_Iio.mp k).le⟩)

end Zitter.BoundElectron
