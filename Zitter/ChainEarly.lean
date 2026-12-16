/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainRanges

/-!
# A phase bound spanning the muon and tau thresholds

For inverse squared mass v up to 1/800 the three-species real part
is more than 4.9 times its pair density. This bound includes both
heavier production thresholds, including the thresholds themselves.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {d e v : ℝ}

/-- The three real parts with the common positive coupling removed. -/
def total (d e v : ℝ) := hilbert (pair 1) v + hilbert (pair d) v + hilbert (pair e) v

/-- The sum of the three pair densities before taking a power. -/
def density (d e v : ℝ) := pair 1 v + pair d v + pair e v

/-- Real part per unit of density. The phase cosine is strictly
increasing as a function of this ratio inside the support. -/
def ratio (d e v : ℝ) := total d e v / density d e v

variable (hd : d ∈ Icc (0.00002339 : ℝ) 0.000023391) (he : e ∈ Ioc (0 : ℝ) 0.000000084)

include hd he in
theorem density_pos (hv : v ∈ Ioo (0 : ℝ) (1 / 4)) : 0 < density d e v :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (pair_pos one_pos hv)
    (pair_nonneg (mu_range hd).1 hv.1.le)) (pair_nonneg he.1 hv.1.le)

private theorem small {r b : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (p : r / 4 < v) (l : r / 5 ≤ b * (v - r / 4)) :
    -b ≤ hilbert (pair r) v - 4.9 * pair r v := by
  rw [(pair_ends hr.1).2 v p.le,mul_zero,sub_zero]
  exact le_trans ((le_div_iff₀ (sub_pos.mpr p)).mpr (by linarith)) (inactive_tail hr hv p)

include hd he in
/-- In the part containing the two heavier pair thresholds, all
levels through the fifth power lie on one side of the phase. -/
theorem early (p : 0 < v) (h : v ≤ 0.00125) : 4.9 < ratio d e v := by
  have a : v ∈ Ioo (0 : ℝ) 1 := ⟨p,by linarith⟩
  rw [ratio, lt_div_iff₀ (density_pos hd he ⟨p,by linarith⟩),density,total]
  have p1 := pair_le_one one_pos p.le
  have q := phase_floor (mu_range hd) a
  by_cases h0 : v ≤ 0.00000005
  · linarith only [p1,pair_le_one (mu_range hd).1 p.le,phase_floor (tau_range he) a,
      electron15 p h0,muon42 hd p h0]
  by_cases h1 : v ≤ 0.000003
  · have l := small (tau_range he) a (by linarith [he.2])
      (b := 0.6) (by linarith [he.2])
    linarith only [l,p1,q,electron109 p h1]
  have l := small (tau_range he) a (by linarith [he.2])
    (b := 0.01) (by linarith [he.2])
  by_cases h2 : v ≤ 0.000006
  · linarith only [p1,l,q,electron1031 p h2]
  by_cases h3 : v ≤ 0.000025
  · have r : d/4 ≤ v := by linarith [hd.2]
    rw [(pair_ends (mu_range hd).1).2 _ r]
    linarith only [l,p1,inactive_floor (mu_range hd) a r,electron88 p h3]
  by_cases h4 : v ≤ 0.00025
  · have b := small (mu_range hd) a (by linarith [hd.2])
      (b := 0.26) (by linarith [hd.2])
    linarith only [p1,b,l,electron64 p h4]
  have b := small (mu_range hd) a (by linarith [hd.2])
    (b := 0.02) (by linarith [hd.2])
  linarith only [p1,b,l,electron494 p h]

end Mixed

end Zitter.BubbleChain
