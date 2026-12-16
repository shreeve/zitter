/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MiranskyWindow

/-!
# An integer multiple of the laboratory interaction misses

Use wide windows for the inverse fine-structure constant I and the
squared ratio L/u of Planck energy to electron rest energy. These are
inputs in a test of a frozen constant-coupling model. The multiplier
is dimensionless. Neither I nor the hierarchy is computed here.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {L u I f a : ℝ} {M P : ℝ → ℝ}

/-- An interval for the log hierarchy with rational endpoints. -/
theorem log_planck_window (hl : 0 < L) (hu : 0 < u)
    (hs : L / u ∈ Icc (560 * 10 ^ 42) (580 * 10 ^ 42)) :
    log L - log u ∈ Icc 103 103.08 := by
  rw [← log_div hl.ne' hu.ne']
  constructor
  · apply (le_log_iff_exp_le (by positivity)).mpr
    calc
      exp 103 = (exp 1) ^ 103 := by rw [← exp_natCast_mul]; norm_num
      _ ≤ (2.7183 : ℝ) ^ 103 :=
        pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_d9]) _
      _ ≤ 560 * 10 ^ 42 := by norm_num
      _ ≤ _ := hs.1
  · apply (log_le_iff_le_exp (by positivity)).mpr
    calc
      L / u ≤ 580 * 10 ^ 42 := hs.2
      _ ≤ (2.71828 : ℝ) ^ 103 * (0.08 + 1) := by norm_num
      _ ≤ (exp 1) ^ 103 * exp 0.08 := by
        apply mul_le_mul _ (add_one_le_exp _) (by norm_num) (by positivity)
        exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 103.08 := by rw [← exp_natCast_mul, ← exp_add]; norm_num

theorem LadderGap.electron_window (h : LadderGap (fun _ => a) L 0 M P)
    (ha : 0 ≤ a) (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : u ∈ Ioc 0 L) (he : M u ^ 2 = u)
    (hs : L / u ∈ Icc (560 * 10 ^ 42) (580 * 10 ^ 42)) :
    4 * a - 1 ∈ Ioo 0.0034591 0.0035504 := by
  obtain ⟨hl, hh⟩ := h.excess ha hm hu he (by norm_num)
    (log_planck_window h.cutoff hu.1 hs)
  constructor <;> linarith

/-- A common multiplier f on the laboratory coupling must exceed
144.0001 but fall below 144.014 to account for this hierarchy. -/
theorem LadderGap.planck_multiplier (h : LadderGap (fun _ => a) L 0 M P)
    (ha : 0 ≤ a) (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : u ∈ Ioc 0 L) (he : M u ^ 2 = u)
    (hs : L / u ∈ Icc (560 * 10 ^ 42) (580 * 10 ^ 42))
    (hi : I ∈ Icc 137.035999 137.03601)
    (hf : 4 * π * I * a = 3 * f) : f ∈ Ioo 144.0001 144.014 := by
  obtain ⟨hl, hh⟩ := h.electron_window ha hm hu he hs
  have hlo' : (1 + 0.0034591) / 4 ≤ a := by linarith
  have hhi' : a ≤ (1 + 0.0035504) / 4 := by linarith
  have hp : 0 < I := by linarith [hi.1]
  have h₁ := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left pi_gt_d6.le (by norm_num : (0 : ℝ) ≤ 4))
      hi.1 (by norm_num) (by positivity)) hlo' (by norm_num) (by positivity)
  have h₂ := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left pi_lt_d4.le (by norm_num : (0 : ℝ) ≤ 4))
      hi.2 hp.le (by norm_num)) hhi' ha (by norm_num)
  constructor <;> linarith

/-- No integer, including any integer charge squared, lies in the window. -/
theorem multiplier_no_integer (n : ℤ) :
    (n : ℝ) ∉ Ioo (144.0001 : ℝ) 144.014 := by
  rintro ⟨h₁, h₂⟩
  have hl : (144 : ℝ) < n := by linarith
  have hh : (n : ℝ) < 145 := by linarith
  norm_cast at hl hh
  omega

end Zitter.MassScale
