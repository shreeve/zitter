/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainUpper
import Zitter.ChainBands

/-!
# The first level of the eleventh power

Where the highest level can be reached, all three pair speeds exceed
0.949. Decrease the inverse mass coordinate. For any level K up to 11,
the gain in each real part then covers the gain in K times the density.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {d e v u K : ℝ}

private theorem near_one (r s : ℝ) (p : 0.949 ≤ r) (l : r ≤ s) (t : s ≤ 1) (k : K ≤ 11) :
    r*(3-r^2)/2 ≤ s*(3-s^2)/2 ∧
    r^2 - K * (r*(3-r^2)/2) ≤ s^2 - K * (s*(3-s^2)/2) := by
  let b := (3-r^2-r*s-s^2)/2
  have a : 0 ≤ b := by
    unfold b
    nlinarith [mul_le_mul (l.trans t) t (show 0 ≤ s by linarith) zero_le_one]
  have h : b ≤ 0.15 := by
    unfold b
    nlinarith [mul_le_mul p (p.trans l) (by norm_num) (by linarith)]
  have f : s*(3-s^2)/2 - r*(3-r^2)/2 = (s-r)*b := by unfold b; ring
  have z : K*b ≤ s+r := by nlinarith [mul_le_mul k h a (by norm_num)]
  have m := sub_nonneg.mpr l
  refine ⟨sub_nonneg.mp (f.symm ▸ mul_nonneg m a),?_⟩
  linear_combination (s-r) * z - K * f

private theorem compare_parts (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 0.000000082 ≤ d)
    (hu : 0 < u) (hv : v < 0.000000002) (l : u ≤ v) (k : K ≤ 11) :
    hilbert (pair d) v - K * pair d v ≤ hilbert (pair d) u - K * pair d u := by
  have a : v < d / 4 := by linarith
  have b := speed_lower hd.1 (s := 0.949) (v := v) (by norm_num) (by linarith)
  have y : speed d v ≤ speed d u := Real.sqrt_le_sqrt
    (sub_le_sub_left (mul_le_mul_of_nonneg_left l (div_nonneg (by norm_num) hd.1.le)) _)
  have r := speed_lt_one hd.1 hu
  obtain ⟨e,g⟩ := near_one _ _ b y r.le k
  have q := wave_mono (show 0 ≤ speed d v by linarith) r y
  have t := wave_ge (speed_pos hd.1 a).le (speed_lt_one hd.1 (hu.trans_le l))
  have j := mul_le_mul e q (by linarith) (show 0 ≤ pair d u from pair_nonneg hd.1 hu.le)
  rw [active hd ⟨hu.trans_le l,a⟩,active hd ⟨hu,l.trans_lt a⟩]
  unfold pair
  linarith only [j,g]

/-- Any superlevel set for a ratio at most 11 is an initial interval
in this high-energy region. -/
theorem high_order (hd : d ∈ Icc (0.00002339 : ℝ) 0.000023391)
    (he : e ∈ Icc (0.000000082 : ℝ) 0.000000084)
    (hu : 0 < u) (hv : v < 0.000000002) (l : u ≤ v) (k : K ≤ 11) (z : K ≤ ratio d e v) :
    K ≤ ratio d e u := by
  rw [ratio,le_div_iff₀ (density_pos hd (as_tau he) ⟨hu.trans_le l,by linarith⟩),
    total,density] at z
  rw [ratio,le_div_iff₀ (density_pos hd (as_tau he) ⟨hu,by linarith⟩),total,density]
  linarith only [z,compare_parts one_range (by norm_num) hu hv l k,
    compare_parts (mu_range hd) (by linarith [hd.1]) hu hv l k,
    compare_parts (tau_range (as_tau he)) he.1 hu hv l k]

end Mixed

end Zitter.BubbleChain
