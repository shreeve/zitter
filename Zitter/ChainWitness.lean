/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainBox

/-!
# Two rigorous reversals of the three-lepton phase

Use four inverse squared masses. Each pair certifies a rise, against
the direction between the two endpoints. A secant estimate at the
last point resolves the narrow tenth-power case.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {d e : ℝ}

theorem tau_box {w : ℝ} (hw : w ∈ Icc (0.000287566 : ℝ) 0.000287604) :
    w^2 ∈ Icc (0.000000082 : ℝ) 0.000000084 := by
  constructor <;> nlinarith [hw.1,hw.2]

theorem as_tau (he : e ∈ Icc (0.000000082 : ℝ) 0.000000084) :
    e ∈ Ioc (0 : ℝ) 0.000000084 := ⟨by linarith [he.1],he.2⟩

private theorem mu_value (hd : d ∈ Icc (0.00002339 : ℝ) 0.000023391) :
    0.719 ≤ pair d 0.0000042 ∧ hilbert (pair d) 0.0000042 ≤ -1.51 := by
  have h := mu_range hd
  have a := speed_lower h.1 (s := 0.53) (v := 0.0000042) (by norm_num) (by linarith [hd.1])
  have b := speed_upper h.1 (s := 0.532) (v := 0.0000042) (by norm_num) (by linarith [hd.2])
  have p : (0.719:ℝ) ≤ pair d 0.0000042 := by
    unfold pair
    nlinarith [mul_le_mul a (show 3-0.532^2 ≤ 3-speed d 0.0000042^2 by nlinarith)
      (by norm_num) (by linarith)]
  have q : pair d 0.0000042 ≤ (0.724:ℝ) := by
    unfold pair
    nlinarith [mul_le_mul b (show 3-speed d 0.0000042^2 ≤ 3-0.53^2 by nlinarith)
      (by nlinarith) (by norm_num)]
  have l : wave (speed d 0.0000042) ≤ 1.19 := by
    refine (wave_mono (by linarith) (by norm_num) b).trans ?_
    rw [wave,show (1+(0.532:ℝ))/(1-0.532) = 383/117 by norm_num,
      log_div (by norm_num) (by norm_num)]
    dyadic_interval [prec := 18]
  refine ⟨p,?_⟩
  rw [active h ⟨by norm_num,by linarith [hd.1]⟩]
  nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ pair d 0.0000042 by linarith)]

variable (hd : d ∈ Icc (0.00002339 : ℝ) 0.000023391) (he : e ∈ Icc (0.000000082 : ℝ) 0.000000084)

include hd he in
/-- A reverse crossing near the muon threshold, uniformly in the mass box. -/
theorem muon_window :
    ratio d e 0.0000042 < 5.4 ∧ 8.67 < ratio d e 0.00001 := by
  have m := mu_range hd
  have t := tau_range (as_tau he)
  constructor
  · rw [ratio,div_lt_iff₀ (density_pos hd (as_tau he) (by norm_num)),total,density]
    have a := real_upper one_range (v := 0.0000042) (by norm_num) (by norm_num)
      (N := 238100) (by norm_num) (t := 12.39) (by dyadic_interval [prec := 16])
    have b := pair_lower one_pos (s := 0.999) (v := 0.0000042)
      (by norm_num) (by norm_num) (by norm_num)
    have c := inactive_nonpos t (v := 0.0000042) (by norm_num) (by linarith [he.2])
    linarith only [a,b,c,(mu_value hd).1,(mu_value hd).2,
      pair_nonneg t.1 (by norm_num : (0:ℝ) ≤ 0.0000042)]
  have p : d/4 < 0.00001 := by linarith [hd.2]
  have q : e/4 < 0.00001 := by linarith [he.2]
  have h : (0.00001:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have b : -1.13 ≤ hilbert (pair d) 0.00001 :=
    le_trans ((le_div_iff₀ (sub_pos.mpr p)).mpr (by linarith [hd.2])) (inactive_tail m h p)
  have c : -0.002 ≤ hilbert (pair e) 0.00001 :=
    le_trans ((le_div_iff₀ (sub_pos.mpr q)).mpr (by linarith [he.2])) (inactive_tail t h q)
  rw [ratio,lt_div_iff₀ (density_pos hd (as_tau he) (by norm_num)),total,density,
    (pair_ends m.1).2 _ p.le,(pair_ends t.1).2 _ q.le]
  linarith only [b,c,electron984 h.1 le_rfl,pair_le_one one_pos h.1.le]

include hd he in
/-- The tau threshold supplies a second window needed for power ten. -/
theorem tau_window :
    ratio d e 0.000000014 < 9 ∧ 9.72 < ratio d e 0.000000032 := by
  have m := mu_range hd
  have t := tau_range (as_tau he)
  constructor
  · have a : (0:ℝ) < 0.000000014 := by norm_num
    have b := real_upper one_range a (by norm_num) (N := 71428572)
      (by norm_num) (t := 18.09) (by dyadic_interval [prec := 16])
    have c := real_upper m a (by linarith [hd.1]) (N := 1671)
      (by linarith [hd.2]) (t := 7.43) (by dyadic_interval [prec := 16])
    have l := real_upper t a (by linarith [he.1]) (N := 6)
      (by linarith [he.2]) (t := 1.8) (by dyadic_interval [prec := 16])
    have f := pair_lower one_pos (s := 0.999) (v := 0.000000014)
      (by norm_num) (by norm_num) a.le
    have g := pair_lower m.1 (s := 0.998) (v := 0.000000014)
      (by norm_num) (by linarith [hd.1]) a.le
    have j := pair_lower t.1 (s := 0.56) (v := 0.000000014)
      (by norm_num) (by linarith [he.1]) a.le
    rw [ratio,div_lt_iff₀ (density_pos hd (as_tau he) (by norm_num)),total,density]
    linarith only [b,c,l,f,g,j]
  have h : (0.000000032:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have q : e/4 < 0.000000032 := by linarith [he.2]
  have w : -0.97 ≤ hilbert (pair e) 0.000000032 := by
    refine le_trans ?_ (inactive_secant t h q)
    have b : 3*e^2/140/(0.000000032*(0.000000032-e/4)) ≤ 0.44 := by
      rw [div_le_iff₀ (mul_pos h.1 (sub_pos.mpr q))]
      nlinarith [he.1,he.2]
    have j : -0.53 ≤ -(e/5)/0.000000032 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith [he.2]
    exact (by norm_num : (-0.97:ℝ) ≤ -0.53-0.44).trans (sub_le_sub j b)
  rw [ratio,lt_div_iff₀ (density_pos hd (as_tau he) (by norm_num)),total,density,
    (pair_ends t.1).2 _ q.le]
  linarith only [w,pair_le_one one_pos h.1.le,pair_le_one m.1 h.1.le,
    electron1558 h.1 le_rfl,muon488 hd h.1 le_rfl]

end Mixed

end Zitter.BubbleChain
