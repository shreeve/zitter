/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapHierarchy
import Zitter.GapOscillator
import Zitter.GapThreshold

/-!
# A common finite window for the three charged leptons

A shifted homogeneous oscillator and the phase estimates give two
universal constants for long bands. All three species use the same
window, including its endpoints.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {k T a u L : ℝ} {M P : ℝ → ℝ}

private theorem phase_upper (hk : k ∈ Ioc 0 (1 / 10)) (ht : T ≤ π / k)
    (hs : 0 < cos (k * (T + 1 / 2)) + sin (k * (T + 1 / 2)) / (2 * k)) :
    T + 49 / 20 ≤ π / k := by
  let z := k * (T + 1 / 2)
  have hp := hk.1
  have he := sin_le (arctan_nonneg.mpr (show 0 ≤ 2 * k by positivity))
  rw [sin_arctan] at he
  have hu : √(1 + (2 * k) ^ 2) ≤ 40 / 39 := (sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [hk.2]⟩
  have hl : 39 / 20 * k ≤ arctan (2 * k) := by
    refine le_trans ?_ he
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hsin : 0 < sin (z + arctan (2 * k)) := by
    rw [sin_add, sin_arctan, cos_arctan]
    have e : sin z * (1 / √(1 + (2 * k) ^ 2)) + cos z * (2 * k / √(1 + (2 * k) ^ 2)) =
        (cos z + sin z / (2 * k)) * (2 * k / √(1 + (2 * k) ^ 2)) := by
      field_simp
      ring
    rw [e]
    exact mul_pos hs (by positivity)
  have hh := (le_div_iff₀ hp).mp ht
  have hle : z + arctan (2 * k) ≤ π := by
    by_contra! hgt
    have hh' : z + arctan (2 * k) - π ≤ π := by
      unfold z
      linarith [hk.2, pi_gt_d2, arctan_le_self (by positivity : 0 ≤ 2 * k)]
    have h := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hgt.le) hh'
    rw [sin_sub_pi] at h
    linarith
  rw [le_div_iff₀ hp]
  unfold z at hle
  linarith

/-- Nonlinear finite-band estimate at zero bare mass.
The shift π/k − log(L/u) lies between 2.45 and 3.75 for
log(L/u) ≥ 64, with k² = a−1/4. -/
theorem LadderGap.miransky (h : LadderGap (fun _ => a) L 0 M P)
    (ha : 0 ≤ a) (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : u ∈ Ioc 0 L) (he : M u ^ 2 = u) (ht : 64 ≤ log L - log u) :
    1 / 4 < a ∧ π / √(a - 1 / 4) - (log L - log u) ∈ Icc (49 / 20) (15 / 4) := by
  have hc := (ladder_threshold ha h.cutoff).mp ⟨M, P, h, hm⟩
  let k := √(a - 1 / 4)
  have hk : 0 < k := sqrt_pos.mpr (sub_pos.mpr hc)
  have hka : a = 1 / 4 + k ^ 2 := by unfold k; rw [sq_sqrt (by linarith)]; ring
  have hh := h.hierarchy hk hka hm hu he ht
  have hsmall : k ∈ Ioc 0 (1 / 10) := by
    refine ⟨hk, ?_⟩
    linarith [(le_div_iff₀ hk).mp (ht.trans hh.2), pi_lt_four]
  obtain ⟨D, N, cd, cn, h0, hT, hp, dd, dn⟩ := h.log_profile (by linarith) hm hu he
  have hs := gap_oscillator hsmall hka (by linarith : 0 ≤ log L - log u)
    cd cn h0 hp dd dn hT
  have hb := phase_upper hsmall hh.2 hs
  change 1 / 4 < a ∧ π / k - (log L - log u) ∈ Icc (49 / 20) (15 / 4)
  exact ⟨hc, by linarith, by linarith [hh.1]⟩

/-- Inversion with rational margins for any supplied interval of log
squared hierarchies. The output 4a−1 is the fractional excess over
the critical interaction. -/
theorem LadderGap.excess {l r : ℝ} (h : LadderGap (fun _ => a) L 0 M P)
    (ha : 0 ≤ a) (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : u ∈ Ioc 0 L) (he : M u ^ 2 = u) (hl : 64 ≤ l)
    (ht : log L - log u ∈ Icc l r) :
    4 * a - 1 ∈ Ioo (4 * (3.141592 / (r + 15 / 4)) ^ 2) (4 * (3.141593 / (l + 49 / 20)) ^ 2) := by
  obtain ⟨hc, h1, h2⟩ := h.miransky ha hm hu he (hl.trans ht.1)
  have hk := sqrt_pos.mpr (sub_pos.mpr hc)
  have hr : 0 < r + 15 / 4 := by linarith [ht.1, ht.2]
  have hl' : 0 < l + 49 / 20 := by linarith
  have ho : 3.141592 / (r + 15 / 4) < √(a - 1 / 4) := by
    have ht' : π / √(a - 1 / 4) ≤ r + 15 / 4 := by linarith [ht.2]
    rw [div_lt_iff₀ hr]
    linarith [(div_le_iff₀ hk).mp ht', pi_gt_d6]
  have hi : √(a - 1 / 4) < 3.141593 / (l + 49 / 20) := by
    have ht' : l + 49 / 20 ≤ π / √(a - 1 / 4) := by linarith [ht.1]
    rw [lt_div_iff₀ hl']
    linarith [(le_div_iff₀ hk).mp ht', pi_lt_d6]
  have he' := sq_sqrt (sub_nonneg.mpr hc.le)
  have he0 : 0 < 3.141592 / (r + 15 / 4) := by positivity
  constructor <;> nlinarith

end Zitter.MassScale
