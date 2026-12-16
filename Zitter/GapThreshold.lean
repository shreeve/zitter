/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapInitial
import Zitter.GapSlope

/-!
# Exact criterion for an everywhere positive solution

Start with M(0)=1, shoot to the first zero of Y=M+xM',
and then rescale that zero to the desired finite cutoff.
A separate comparison theorem ensures uniqueness on the band.
The overall negative and identically zero solutions are not
included in the strictly positive branch.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

variable {a L : ℝ} {Y : ℝ → ℝ}

private theorem average_pos (hy : Continuous Y) (he : Y 0 = 1)
    (hn : ∀ t ∈ Icc 0 L, 0 ≤ Y t) (x : ℝ) (hx : x ∈ Icc 0 L) :
    0 < gapAverage Y x := by
  apply intervalIntegral.integral_pos zero_lt_one (by fun_prop)
  · intro t ht
    exact hn _ ⟨mul_nonneg hx.1 ht.1.le, (mul_le_of_le_one_right hx.1 ht.2).trans hx.2⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [he]⟩

private theorem first_zero (hy : Continuous Y) (he : Y 0 = 1)
    (hz : ∃ t ∈ Icc 0 L, Y t ≤ 0) :
    ∃ R ∈ Ioc 0 L, Y R = 0 ∧ ∀ t ∈ Icc 0 R, 0 ≤ Y t := by
  have hc : IsCompact (Icc 0 L ∩ {t | Y t ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le hy continuous_const)
  obtain ⟨R, ⟨hr, hR⟩, least⟩ := hc.exists_isLeast hz
  change Y R ≤ 0 at hR
  have hp : 0 < R := hr.1.lt_of_ne (by rintro rfl; linarith)
  obtain ⟨t, ht, et⟩ := intermediate_value_Icc' hp.le hy.continuousOn
    (show (0 : ℝ) ∈ Icc (Y R) (Y 0) from ⟨hR, by linarith⟩)
  have htr := least (show t ∈ Icc 0 L ∩ {u | Y u ≤ 0}
    from ⟨⟨ht.1, ht.2.trans hr.2⟩, et.le⟩)
  have eq : Y R = 0 := by rwa [le_antisymm htr ht.2]
  refine ⟨R, ⟨hp, hr.2⟩, eq, ?_⟩
  intro u hu
  by_contra! hneg
  have e := least (show u ∈ Icc 0 L ∩ {t | Y t ≤ 0}
    from ⟨⟨hu.1, hu.2.trans hr.2⟩, hneg.le⟩)
  rw [le_antisymm hu.2 e, eq] at hneg
  exact lt_irrefl _ hneg

/-- At every supercritical constant coefficient, a normalized
solution hits the zero-source boundary while its mass is positive. -/
theorem gap_shoot (ha : 1 / 4 < a) :
    ∃ (R : ℝ) (M P : ℝ → ℝ), LadderGap (fun _ => a) R 0 M P ∧
      M 0 = 1 ∧ ∀ t ∈ Icc 0 R, 0 < M t := by
  let d := (a - 1 / 4) / 2
  let r := (1 / 4 + d) / d
  let T := r * exp (1 / d)
  have hd : 0 < d := by unfold d; linarith
  have hr : 0 < r := by unfold r; positivity
  have ht : r ≤ T := le_mul_of_one_le_right hr.le (one_le_exp (by positivity))
  have hl := hr.trans_le ht
  have ha' : 0 < a := by linarith
  obtain ⟨Y, hy, he, hh⟩ := gap_initial ha' hl
  have hz : ∃ t ∈ Icc 0 T, Y t ≤ 0 := by
    by_contra! hn
    have h := hh T ⟨hl, le_rfl⟩
    have hm := average_pos hy he (fun t ht' => (hn t ht').le)
    have ho := (h.order (fun _ _ => ha'.le) hm).2
    have hc (t : ℝ) (ht' : t ∈ Ioo r T) :
        1 / 4 + d ≤ a * t / (t + gapAverage Y t ^ 2) := by
      have hp := hr.trans ht'.1
      have hm' := hm t ⟨hp.le, ht'.2.le⟩
      have hm1 := ho ⟨le_rfl, hl.le⟩ ⟨hp.le, ht'.2.le⟩ hp.le
      rw [gapAverage_zero, he] at hm1
      have e := (div_lt_iff₀ hd).mp ht'.1
      have f : gapAverage Y t ^ 2 ≤ 1 := by nlinarith
      apply (le_div_iff₀ (by positivity)).mpr
      have hda : a = 1 / 4 + 2 * d := by unfold d; ring
      nlinarith [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 1 / 4 + d)]
    have hx := h.band_limit ha'.le hm (hn T ⟨hl.le, le_rfl⟩) ⟨hr, ht⟩ hc
    have e : log T - log r = 1 / d := by
      unfold T
      rw [log_mul hr.ne' (exp_pos _).ne', log_exp]
      ring
    rw [e, mul_one_div, div_self hd.ne'] at hx
    exact lt_irrefl _ hx
  obtain ⟨R, hR, z, hn⟩ := first_zero hy he hz
  have h := hh R hR
  rw [z] at h
  exact ⟨R, _, _, h, (gapAverage_zero _).trans he, average_pos hy he hn⟩

/-- A finite cutoff, fixed nonnegative coefficient and zero source.
A strictly positive mass function exists precisely above a = 1/4.
Its restriction to the band is unique by positive comparison. -/
theorem ladder_threshold (ha : 0 ≤ a) (hl : 0 < L) :
    (∃ M P, LadderGap (fun _ => a) L 0 M P ∧ ∀ t ∈ Icc 0 L, 0 < M t) ↔
      1 / 4 < a := by
  constructor
  · rintro ⟨M, P, h, hm⟩
    by_contra! hle
    have hx : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hl.le⟩
    exact (hm 0 hx).ne' (h.no_gap (fun _ _ => ⟨ha, hle⟩) 0 hx)
  · intro hab
    obtain ⟨R, M, P, h, _, hm⟩ := gap_shoot hab
    have hr := h.cutoff
    let s := √(L / R)
    have hs : 0 < s := by unfold s; positivity
    have he : s ^ 2 * R = L := by
      unfold s
      rw [sq_sqrt (by positivity)]
      field_simp
    have g := h.dilate hs
    rw [he, mul_zero] at g
    refine ⟨_, _, g, ?_⟩
    intro t ht
    apply mul_pos hs (hm _ _)
    exact ⟨div_nonneg ht.1 (by positivity), (div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm, he]; exact ht.2)⟩

end Zitter.MassScale
