/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainWave

/-!
# Bounds for three charged leptons

Work in a box of squared mass ratios slightly wider than the input
intervals. The lower estimates use the exact logarithm with explicit
rational bounds on the speed. The kernel checks the log enclosures.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut

variable {d e v : ℝ}

theorem one_range : (1:ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one,le_rfl⟩

theorem mu_range (hd : d ∈ Icc (0.00002339 : ℝ) 0.000023391) : d ∈ Ioc (0 : ℝ) 1 := by
  constructor <;> linarith [hd.1,hd.2]

theorem tau_range (he : e ∈ Ioc (0 : ℝ) 0.000000084) : e ∈ Ioc (0 : ℝ) 1 :=
  ⟨he.1, by linarith [he.2]⟩

theorem mass_box {u w : ℝ} (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
    (hw : w ∈ Icc (0.000287566 : ℝ) 0.000287604) :
    u^2 ∈ Icc (0.00002339 : ℝ) 0.000023391 ∧ w^2 ∈ Ioc (0 : ℝ) 0.000000084 := by
  constructor
  · constructor <;> nlinarith [hu.1,hu.2]
  constructor <;> nlinarith [hw.1,hw.2]

theorem electron15 (p : 0 < v) (h : v ≤ 0.00000005) :
    15 ≤ hilbert (pair 1) v := by
  have a : (16.69:ℝ) ≤ log 18000000 := by dyadic_interval [prec := 16]
  have b := large_real one_range p
    (show (0:ℝ) < 0.99999989 by norm_num) (by norm_num) (by linarith)
    (show (0:ℝ) < 18000000 by norm_num) (by norm_num) (by norm_num) a
  exact le_trans (by norm_num) b

theorem electron109 (p : 0 < v) (h : v ≤ 0.000003) :
    10.9 ≤ hilbert (pair 1) v := by
  have a : (12.60:ℝ) ≤ log 320000 := by dyadic_interval [prec := 16]
  have b := large_real one_range p
    (show (0:ℝ) < 0.9999939 by norm_num) (by norm_num) (by linarith)
    (show (0:ℝ) < 320000 by norm_num) (by norm_num) (by norm_num) a
  exact le_trans (by norm_num) b

theorem electron1031 (p : 0 < v) (h : v ≤ 0.000006) :
    10.31 ≤ hilbert (pair 1) v := by
  have a : (11.99:ℝ) ≤ log 165000 := by dyadic_interval [prec := 16]
  have b := large_real one_range p
    (show (0:ℝ) < 0.9999879 by norm_num) (by norm_num) (by linarith)
    (show (0:ℝ) < 165000 by norm_num) (by norm_num) (by norm_num) a
  exact le_trans (by norm_num) b

theorem electron88 (p : 0 < v) (h : v ≤ 0.000025) :
    8.8 ≤ hilbert (pair 1) v := by
  have a : (10.5:ℝ) ≤ log 39000 := by dyadic_interval [prec := 16]
  have b := large_real one_range p
    (show (0:ℝ) < 0.999949 by norm_num) (by norm_num) (by linarith)
    (show (0:ℝ) < 39000 by norm_num) (by norm_num) (by norm_num) a
  exact le_trans (by norm_num) b

theorem electron494 (p : 0 < v) (h : v ≤ 0.00125) :
    4.94 ≤ hilbert (pair 1) v := by
  have a : (6.631:ℝ) ≤ log 763 := by dyadic_interval [prec := 16]
  have b := large_real one_range p
    (show (0:ℝ) < 0.9974 by norm_num) (by norm_num) (by linarith)
    (show (0:ℝ) < 763 by norm_num) (by norm_num) (by norm_num) a
  exact le_trans (by norm_num) b

theorem muon42 (hd : d ∈ Icc (0.00002339 : ℝ) 0.000023391)
    (p : 0 < v) (h : v ≤ 0.00000005) :
    4.2 ≤ hilbert (pair d) v := by
  have a : (5.92:ℝ) ≤ log 395 := by dyadic_interval [prec := 16]
  have b := large_real (mu_range hd) p
    (show (0:ℝ) < 0.995 by norm_num) (by norm_num) (by linarith [hd.1])
    (show (0:ℝ) < 395 by norm_num) (by norm_num) (by norm_num) a
  exact le_trans (by norm_num) b

theorem electron64 (p : 0 < v) (h : v ≤ 0.00025) :
    6.4 ≤ hilbert (pair 1) v := by
  have a : (8.08:ℝ) ≤ log 3280 := by dyadic_interval [prec := 16]
  have b := large_real one_range p
    (show (0:ℝ) < 0.9994 by norm_num) (by norm_num) (by linarith)
    (show (0:ℝ) < 3280 by norm_num) (by norm_num) (by norm_num) a
  exact le_trans (by norm_num) b

theorem electron984 (p : 0 < v) (h : v ≤ 0.00001) :
    9.84 ≤ hilbert (pair 1) v := by
  have a : (11.507:ℝ) ≤ log 99700 := by dyadic_interval [prec := 16]
  have b := large_real one_range p
    (show (0:ℝ) < 0.99997995 by norm_num) (by norm_num) (by linarith)
    (show (0:ℝ) < 99700 by norm_num) (by norm_num) (by norm_num) a
  exact le_trans (by norm_num) b

theorem electron1558 (p : 0 < v) (h : v ≤ 0.000000032) :
    15.58 ≤ hilbert (pair 1) v := by
  have a : (17.25:ℝ) ≤ log 31100000 := by dyadic_interval [prec := 16]
  have b := large_real one_range p
    (show (0:ℝ) < 0.9999999359 by norm_num) (by norm_num) (by linarith)
    (show (0:ℝ) < 31100000 by norm_num) (by norm_num) (by norm_num) a
  exact le_trans (by norm_num) b

theorem muon488 (hd : d ∈ Icc (0.00002339 : ℝ) 0.000023391)
    (p : 0 < v) (h : v ≤ 0.000000032) :
    4.88 ≤ hilbert (pair d) v := by
  have a : (6.58:ℝ) ≤ log 725 := by dyadic_interval [prec := 16]
  have b := large_real (mu_range hd) p
    (show (0:ℝ) < 0.99725 by norm_num) (by norm_num) (by linarith [hd.1])
    (show (0:ℝ) < 725 by norm_num) (by norm_num) (by norm_num) a
  exact le_trans (by norm_num) b

end Mixed

end Zitter.BubbleChain
