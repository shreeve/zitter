/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnBallScale
import Zitter.BoundSnRadius

/-!
# Tin-118 with average charge density nonincreasing
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {B d c x k g₀ η expG refG ε : ℝ} {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

theorem Central.sn_static (a : Central μ) (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (p : 1 ≤ x) (q : x ≤ 1.004)
    (l : 3.8071 * (x * (1 + 0.86212 * (x - 1)) * 0.00000380551) < k)
    (j : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (3 / 5 * (x * snA) ^ 2)) :
    magneticG μ B 1 - diracG (μ.real univ) < k := by
  have w := sn_window hd
  rw [← hz] at w
  have h : 0 < μ.real univ := by linarith only [w.1]
  have u : μ.real univ < 1 := by linarith only [w.2]
  have g := (filled_ceiling a one_pos hB h u (mul_pos (one_pos.trans_le p) snA_pos) i j).2.2.1
  exact (sub_le_sub_right g _).trans_lt ((sn_ball_envelope w hB p q).trans_lt l)

/-- With nonincreasing mean density all three ceilings improve. At the
upper muonic radius used here the static shift is below the reference
threshold even before subtracting the difference between g readings. -/
theorem Central.sn_static_limits (a : Central μ) (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ) (hc : 386.15 ≤ c) :
    let M := ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ
    let z := μ.real univ
    let g := magneticG μ B 1 - diracG z
    (M ≤ z * (4.6342 / c) ^ 2 → g < 0.000014488) ∧
    (M ≤ z * (4.6425 / c) ^ 2 → g < 0.000014537) ∧
    (M ≤ z * (4.6485 / c) ^ 2 → g < 0.000014572) := by
  have h : 0 < μ.real univ := by rw [hz]; linarith only [(sn_window hd).1]
  have m (r : ℝ) (hr : 0 ≤ r) : (r / c) ^ 2 ≤ (r / 386.15) ^ 2 := by gcongr
  refine ⟨fun j => a.sn_static hB hd hz i (x := 1) le_rfl (by norm_num) (by norm_num) ?_,
    fun j => a.sn_static hB hd hz i (x := 1.0018) (by norm_num) (by norm_num) (by norm_num) ?_,
    fun j => a.sn_static hB hd hz i (x := 1.0031) (by norm_num) (by norm_num) (by norm_num) ?_⟩
  all_goals
    refine j.trans (mul_le_mul_of_nonneg_left ((m _ (by norm_num)).trans ?_) h.le)
    norm_num [snA]

/-- Results in fm with the same fixed reference as tin118_radius.
The mean-density condition concerns all enclosed charges, independently
of electron scattering or any parametric nuclear fit. -/
theorem Central.tin118_radius (a : Central μ) (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ) (hc : 386.15 ≤ c)
    (b : 0.000014489 ≤ g₀) (p : 0 < η) (q : η ≤ 1)
    (h : expG - refG = η * (magneticG μ B 1 - diracG (μ.real univ) - g₀)) :
    let M := ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ
    (1.9105620581 ≤ expG → refG ≤ 1.910562008 → μ.real univ * (4.6425 / c) ^ 2 < M) ∧
    (1.9105620590 ≤ expG → refG ≤ 1.910561975 → μ.real univ * (4.6485 / c) ^ 2 < M) := by
  obtain ⟨u, v⟩ := (a.sn_static_limits hB hd hz i hc).2
  obtain ⟨r, s⟩ := sn_targets b p q h
  constructor
  · exact fun e t => lt_of_not_ge (fun j => by linarith only [r e t, u j])
  exact fun e t => lt_of_not_ge (fun j => by linarith only [s e t, v j])

/-- The finite-size change has the opposite sign to the measured excess
in this range. Hence any other changes must more than cover that excess. -/
theorem Central.tin118_budget (a : Central μ) (hB : B ≠ 0)
    (hd : d ∈ Icc 137.035999 137.036001) (hz : μ.real univ = 50 / d)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ) (hc : 386.15 ≤ c)
    (j : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (4.6342 / c) ^ 2)
    (b : 0.000014489 ≤ g₀) (p : 0 < η)
    (h : expG - refG = η * (magneticG μ B 1 - diracG (μ.real univ) - g₀) + ε) :
    expG - refG + η * 0.000000001 < ε := by
  have v := (a.sn_static_limits hB hd hz i hc).1 j
  linarith only [h, mul_lt_mul_of_pos_left v p, mul_le_mul_of_nonneg_left b p.le]

end Zitter.BoundElectron
