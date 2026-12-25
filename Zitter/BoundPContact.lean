/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundHydrogenLevels

/-!
# The point on the 2p boundary with a given sum of energies
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem p_balance {S : ℝ} (hs : S ∈ Ioo (√((1 : ℝ) / 2) + √((3 : ℝ) / 4)) 2) :
    ∃ z ∈ Ioo (0 : ℝ) 1,
      channelEnergy (singleShell z 0) 1 + channelEnergy (singleShell z 0) (-2) = S := by
  let F := fun x : ℝ => x + √(x ^ 2 + (1 - x ^ 2) ^ 2)
  have c : Continuous F := by unfold F; fun_prop
  let t := √((1 : ℝ) / 2)
  have g : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have w₀ : 0 < t := by unfold t; positivity
  have a : F t < S := by
    unfold F
    rw [g,show (1 / 2 : ℝ) + (1 - 1 / 2) ^ 2 = 3 / 4 by norm_num]
    exact hs.1
  have b : S < F 1 := by
    norm_num [F]
    linarith only [hs.2]
  obtain ⟨x,i,w⟩ := intermediate_value_Icc (by nlinarith only [g] : t ≤ 1)
    c.continuousOn (show S ∈ Icc (F t) (F 1) from ⟨a.le,b.le⟩)
  have u : x < 1 := i.2.lt_of_ne (by rintro rfl; exact b.ne w.symm)
  have o : t < x := i.1.lt_of_ne (fun he => a.ne (by rw [he,w]))
  obtain ⟨p,j,q⟩ := p_match_lower (e := x) ⟨w₀.trans o,u⟩
    (by nlinarith only [g,pow_lt_pow_left₀ o w₀.le (show (2 : ℕ) ≠ 0 by decide)])
  have h := single_total p.1.le 0
  have v := (channel_minimum (singleShell (root (2 * x ^ 2 - 1)) 0)
    (k := -2) (by norm_num) (by rw [h]; exact p.1) (by rw [h]; exact p.2)).2.1.1
  refine ⟨_,p,?_⟩
  rw [j,← w]
  unfold F
  rw [← q,add_sub_cancel, Real.sqrt_sq v.le]

/-- Moving southwest of a point on the sharp boundary in (e,-E)
coordinates is impossible. The touching charge is unique. -/
theorem p_contact (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (p : 0 < z) (q : z < 1)
    (a : channelEnergy μ 1 ≤ channelEnergy (singleShell z 0) 1)
    (b : channelEnergy (singleShell z 0) (-2) ≤ channelEnergy μ (-2)) :
    μ = singleShell z 0 := by
  have t := single_total p.le 0
  have i : 0 < (singleShell z 0).real univ := by rwa [t]
  have j : (singleShell z 0).real univ < 1 := by rwa [t]
  have k := p_doublet i j
  have u := p_doublet hz hu
  have v := k.2.2.2.mpr (by rw [t])
  have l := (channel_minimum μ (k := 1) (by norm_num) hz hu).2.1.1
  have g := (channel_minimum (singleShell z 0) (k := -2) (by norm_num) i j).2.1.1
  have A := pow_le_pow_left₀ (sub_nonneg.mpr u.2.1.le)
    (sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le a 2) two_pos.le) le_rfl) 2
  have B := pow_le_pow_left₀ g.le b 2
  have d : channelEnergy μ (-2) = channelEnergy (singleShell z 0) (-2) :=
    (pow_left_inj₀ (g.le.trans b) g.le (by decide : (2 : ℕ) ≠ 0)).mp
      (by linarith only [u.2.2.1,A,B,v])
  have h := u.2.2.2.mp (by linarith only [u.2.2.1,A,B,v])
  have f := ((circular_charge (by norm_num : (1 : ℝ) ≤ 2) hz hu).2.2.mpr h).symm
  rw [d,circularCharge_point (by norm_num) p q] at f
  exact h.trans (congrArg (fun y => singleShell y 0) f)

end Zitter.BoundElectron
