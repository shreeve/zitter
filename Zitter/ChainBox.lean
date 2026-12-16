/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainBelow

/-!
# One-sided bounds for the real part on the cut

The identity (1+z)/(1-z) = (1+z)^2 d/(4v) bounds the logarithm
by log(d/v). Near a pair threshold a direct speed bound is sharper.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {d v b s t N : ℝ}

theorem speed_lower (hd : 0 < d) (hs : 0 ≤ s) (h : 4 * v ≤ (1 - s ^ 2) * d) :
    s ≤ speed d v := by
  have e : 1 - 4/d*v ≥ s^2 := by field_simp; nlinarith
  exact (Real.le_sqrt hs ((sq_nonneg s).trans e)).mpr e

theorem pair_lower (hd : 0 < d) (hs : 0 ≤ s) (h : 4 * v ≤ (1 - s ^ 2) * d) (hv : 0 ≤ v) :
    s ≤ pair d v := (speed_lower hd hs h).trans (speed_le_pair hd hv)

theorem log_upper (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v)
    (m : v < d / 4) (h : d ≤ N * v) :
    wave (speed d v) ≤ log N := by
  have p := hd.1
  have z := sub_pos.mpr (speed_lt_one p hv)
  have b := (speed_range p hv.le).1
  have c := (speed_range p hv.le).2
  apply log_le_log (by positivity : 0 < (1+speed d v)/(1-speed d v))
  have e : (1+speed d v)/(1-speed d v) = (1+speed d v)^2 * d / (4 * v) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have q := speed_sq p m.le
    field_simp at q
    linear_combination (1 + speed d v) * q
  rw [e,div_le_iff₀ (by positivity)]
  have a : (1+speed d v)^2 ≤ 4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right a p.le]

/-- Upper envelope for the real part in the active region. -/
theorem real_upper (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v)
    (m : v < d / 4) (h : d ≤ N * v) (w : log N ≤ t) :
    hilbert (pair d) v ≤ t - 5/3 := by
  have b := speed_pos hd.1 m
  have q := speed_lt_one hd.1 hv
  have r := wave_ge b.le q
  have l := (log_upper hd hv m h).trans w
  have p := mul_le_of_le_one_left (show 0 ≤ wave (speed d v) by linarith)
    (pair_le_one hd.1 hv.le)
  rw [active hd ⟨hv,m⟩]
  nlinarith

/-- When the logarithm is below the level, the phase test is negative. -/
theorem real_sub_upper (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v)
    (m : v < d / 4) (h : d ≤ N * v) (w : log N ≤ t) :
    hilbert (pair d) v - t * pair d v ≤ -(5/3:ℝ) := by
  have b := speed_pos hd.1 m
  have q := speed_lt_one hd.1 hv
  have l := (log_upper hd hv m h).trans w
  rw [active hd ⟨hv,m⟩]
  nlinarith [mul_le_mul_of_nonneg_left l (pair_nonneg hd.1 hv.le)]

theorem speed_upper (hd : 0 < d) (hs : 0 ≤ s) (h : (1 - s ^ 2) * d ≤ 4 * v) :
    speed d v ≤ s := by
  rw [speed,Real.sqrt_le_iff]
  exact ⟨hs,by field_simp; nlinarith⟩

end Mixed

end Zitter.BubbleChain
