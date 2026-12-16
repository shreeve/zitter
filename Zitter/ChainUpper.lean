/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainWitness

/-!
# The high phase level for eleven insertions

The highest zero of U₁₀ can only be reached at inverse squared masses
below 2 × 10⁻⁹. We separate the two heavy thresholds and use rational
logarithm enclosures and a one-sided bound below tau production.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {d e v : ℝ}
variable (hd : d ∈ Icc (0.00002339 : ℝ) 0.000023391)
  (he : e ∈ Icc (0.000000082 : ℝ) 0.000000084)

include hd he in
private theorem two {a b A B s L : ℝ} (p : 0 < v) (h : v ≤ 0.000005)
    (l : 1 ≤ A * v) (r : d ≤ B * v) (u : log A ≤ a) (w : log B ≤ b)
    (k : 0 ≤ s) (y : 4 * v ≤ (1 - s ^ 2) * d)
    (t : hilbert (pair e) v - 10.6 * pair e v ≤ L)
    (z : a - 5 / 3 + (b - 5 / 3) + L < 10.6 * (0.999 + s)) :
    ratio d e v < 10.6 := by
  have m := mu_range hd
  have e1 := real_upper one_range p (by linarith) l u
  have e2 := real_upper m p (by linarith [hd.1]) r w
  have f := pair_lower one_pos (s := 0.999) (v := v) (by norm_num) (by linarith) p.le
  have g := pair_lower m.1 k y p.le
  rw [ratio,div_lt_iff₀ (density_pos hd (as_tau he) ⟨p,by linarith⟩),total,density]
  linarith only [e1,e2,f,g,t,z]

include hd he in
private theorem head_bound (p : 0.000000002 ≤ v) (h : v ≤ 0.00000003) :
    ratio d e v < 10.6 := by
  have t := tau_range (as_tau he)
  have l : 0 < v := by linarith
  have q : v ≤ 0.000005 := by linarith
  by_cases f : v ≤ 0.000000011
  · have m := real_upper t l (by linarith [he.1]) (N := 42)
      (by linarith [he.2]) (t := 3.74) (by dyadic_interval [prec := 16])
    have g := pair_lower t.1 (s := 0.68) (v := v) (by norm_num) (by linarith [he.1]) l.le
    refine two hd he l q (A := 500000000) (B := 11696) (a := 20.04) (b := 9.37)
      (s := 0.997) (L := -5.13) (by linarith) (by linarith [hd.2])
      (by dyadic_interval [prec := 16]) (by dyadic_interval [prec := 16])
      (by norm_num) (by linarith [hd.1]) ?_ (by norm_num)
    linarith only [m,g]
  by_cases a : v < e / 4
  · have m := real_sub_upper t l a (N := 8) (t := 10.6)
      (by linarith [he.2]) (by dyadic_interval [prec := 16])
    exact two hd he l q (A := 90909091) (B := 2127) (a := 18.33) (b := 7.67)
      (s := 0.997) (by linarith) (by linarith [hd.2])
      (by dyadic_interval [prec := 16]) (by dyadic_interval [prec := 16])
      (by norm_num) (by linarith [hd.1]) m (by norm_num)
  have m := inactive_upper t (show v ∈ Ioo (0 : ℝ) 1 from ⟨l,by linarith⟩) (le_of_not_gt a)
  have z : -(e/5)/v ≤ -0.45 := (div_le_iff₀ l).mpr (by linarith [he.1])
  refine two hd he l q (A := 48780488) (B := 1142) (a := 17.71) (b := 7.05)
    (s := 0.997) (L := -0.45) (by linarith [he.1]) (by linarith [hd.2,he.1])
    (by dyadic_interval [prec := 16]) (by dyadic_interval [prec := 16])
    (by norm_num) (by linarith [hd.1]) ?_ (by norm_num)
  linarith only [m.trans z,pair_nonneg t.1 l.le]

include hd he in
private theorem mid_bound (p : 0.00000003 ≤ v) (h : v ≤ 0.000005) :
    ratio d e v < 10.6 := by
  have t := tau_range (as_tau he)
  have l : 0 < v := by linarith
  have m : hilbert (pair e) v - 10.6 * pair e v ≤ 0 := by
    have g := inactive_nonpos t (show v ∈ Ioo (0 : ℝ) 1 from ⟨l,by linarith⟩)
      (by linarith [he.2])
    linarith only [g,pair_nonneg t.1 l.le]
  by_cases f : v ≤ 0.0000002
  · exact two hd he l h (A := 33333334) (B := 780) (a := 17.33) (b := 6.66)
      (s := 0.98) (by linarith) (by linarith [hd.2])
      (by dyadic_interval [prec := 16]) (by dyadic_interval [prec := 16])
      (by norm_num) (by linarith [hd.1]) m (by norm_num)
  by_cases g : v ≤ 0.000001
  · exact two hd he l h (A := 5000000) (B := 117) (a := 15.43) (b := 4.77)
      (s := 0.9) (by linarith) (by linarith [hd.2])
      (by dyadic_interval [prec := 16]) (by dyadic_interval [prec := 16])
      (by norm_num) (by linarith [hd.1]) m (by norm_num)
  exact two hd he l h (A := 1000000) (B := 24) (a := 13.82) (b := 3.18)
    (s := 0.38) (by linarith) (by linarith [hd.2])
    (by dyadic_interval [prec := 16]) (by dyadic_interval [prec := 16])
    (by norm_num) (by linarith [hd.1]) m (by norm_num)

include hd he in
/-- The ratio cannot reach 10.6 outside a small interval next to zero. -/
theorem below_high_level (p : 0.000000002 ≤ v) (h : v < 1 / 4) :
    ratio d e v < 10.6 := by
  rcases le_total v 0.00000003 with a|a
  · exact head_bound hd he p a
  rcases le_total v 0.000005 with b|b
  · exact mid_bound hd he a b
  have m := mu_range hd
  have t := tau_range (as_tau he)
  have l : 0 < v := by linarith
  have u : v ∈ Ioo (0:ℝ) 1 := ⟨l,by linarith⟩
  have c := real_sub_upper one_range l h (N := 200000) (t := 12.21)
    (by linarith) (by dyadic_interval [prec := 16])
  have j := inactive_nonpos t u (by linarith [he.2])
  have i : hilbert (pair d) v - 10.6 * pair d v ≤ 0 := by
    rcases lt_or_ge v (d / 4) with f|f
    · exact (real_sub_upper m l f (N := 5) (t := 10.6)
        (by linarith [hd.2]) (by dyadic_interval [prec := 16])).trans (by norm_num)
    linarith only [inactive_nonpos m u f,pair_nonneg m.1 l.le]
  rw [ratio,div_lt_iff₀ (density_pos hd (as_tau he) ⟨l,h⟩),total,density]
  linarith only [c,i,j,pair_le_one one_pos l.le,pair_nonneg t.1 l.le]

end Mixed

end Zitter.BubbleChain
