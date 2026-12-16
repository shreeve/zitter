/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LeptonBound

/-!
# Certified mass-dependent two-loop coefficients for the electron

External data: 2022 CODATA mass ratios m_e/m_μ = 0.00483633170(11)
and m_e/m_τ = 0.000287585(19). One quoted uncertainty on either side
defines a sensitivity window. No fitted g-factor enters the bounds.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Real Set

variable {r a b l u : ℝ}

private def taylor (x : ℝ) := ∑ i ∈ Finset.range 10, x^i / (i.factorial : ℝ)

private theorem exp_bounds (n : ℕ) {x : ℝ} (hx : n ≤ x) (hy : x ≤ (n : ℝ) + 1) :
    2.7182818283^n * taylor (x-n) ≤ exp x ∧
    exp x * taylor (n+1-x) ≤ 2.7182818286^(n+1) := by
  have e (k : ℕ) : exp (k : ℝ) = exp 1 ^ k := by simp
  have p (v : ℝ) (hv : 0 ≤ v) : 0 ≤ taylor v := by unfold taylor; positivity
  constructor
  · have t : taylor (x-n) ≤ exp (x-n) := sum_le_exp_of_nonneg (sub_nonneg.mpr hx) _
    have k := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n
    rw [← e] at k
    have s := mul_le_mul k t (p _ (sub_nonneg.mpr hx)) (exp_pos _).le
    rwa [← exp_add, add_sub_cancel] at s
  · have t : taylor (n+1-x) ≤ exp (n+1-x) := sum_le_exp_of_nonneg (sub_nonneg.mpr hy) _
    refine (mul_le_mul_of_nonneg_left t (exp_pos _).le).trans ?_
    rw [← exp_add, add_sub_cancel, ← Nat.cast_add_one, e]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _

private theorem log_bounds (n : ℕ) (h : r ∈ Icc a b) (ha : 0 < a)
    (hl : n ≤ l) (hl' : l ≤ (n : ℝ) + 1) (hu : n ≤ u) (hu' : u ≤ (n : ℝ) + 1)
    (p : 2.7182818286 ^ (n + 1) * b ^ 2 ≤ taylor (n + 1 - l))
    (q : 1 ≤ 2.7182818283 ^ n * taylor (u - n) * a ^ 2) :
    -log (r ^ 2) ∈ Icc l u := by
  have hr := ha.trans_le h.1
  have hr' := sq_pos_of_pos hr
  have e : exp l*r^2 ≤ 1 := by
    have t := (exp_bounds n hl hl').2
    have k := mul_le_mul_of_nonneg_right t (sq_nonneg b)
    have bpos := ha.trans_le (h.1.trans h.2)
    have z := (show 0 < (2.7182818286 : ℝ)^(n+1)*b^2 by positivity).trans_le p
    apply le_of_mul_le_mul_left _ z
    have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h.2 2)
      (mul_pos (exp_pos l) z).le
    linarith only [k,g,p]
  have f : 1 ≤ exp u*r^2 :=
    q.trans (mul_le_mul (exp_bounds n hu hu').1 (pow_le_pow_left₀ ha.le h.1 2)
      (sq_nonneg _) (exp_pos _).le)
  rw [← log_inv, mem_Icc, le_log_iff_exp_le (by positivity), log_le_iff_le_exp (by positivity),
    ← one_div, le_div_iff₀ hr', div_le_iff₀ hr']
  exact ⟨e,f⟩

private theorem mu_log (h : r ∈ Icc (0.00483633159 : ℝ) 0.00483633181) :
    -log (r ^ 2) ∈ Icc (10.663197 : ℝ) 10.663198 := by
  apply log_bounds 10 h <;> norm_num [taylor, Finset.sum_range_succ, Nat.factorial]

private theorem tau_log (h : r ∈ Icc (0.000287566 : ℝ) 0.000287604) :
    -log (r ^ 2) ∈ Icc (16.30 : ℝ) 16.32 := by
  apply log_bounds 16 h <;> norm_num [taylor, Finset.sum_range_succ, Nat.factorial]

private theorem numerical (h : r ∈ Icc a b) (ha : 0 < a) (hb : b ≤ 1 / 2)
    (t : -log (r ^ 2) ∈ Icc l u) (hl : 1 ≤ l) :
    lepton (r ^ 2) ∈ Icc
      (a^2/45 - (b^2)^2*(u/140-9/19600) - (b^2)^3*(2+u)/125)
      (b^2/45 - (a^2)^2*(l/140-9/19600)) ∧
    approximation (r ^ 2) - lepton (r ^ 2) ≤ (b^2)^3*(2+u)/125 := by
  have p := ha.trans_le h.1
  have q := pow_le_pow_left₀ ha.le h.1 2
  have v := pow_le_pow_left₀ p.le h.2 2
  have k := pow_le_pow_left₀ p.le (h.2.trans hb) 2
  obtain ⟨lo,hi⟩ := heavy_bound (sq_pos_of_pos p) (by linarith)
  have z : 0 ≤ -log (r ^ 2)/140-9/19600 := by linarith [t.1]
  have e : (r ^ 2)^3*(2-log (r ^ 2)) ≤ (b^2)^3*(2+u) := mul_le_mul
    (pow_le_pow_left₀ (sq_nonneg _) v 3) (by linarith [t.2]) (by linarith [t.1]) (by positivity)
  have j : (r ^ 2)^2*(-log (r ^ 2)/140-9/19600) ≤ (b^2)^2*(u/140-9/19600) :=
    mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) v 2) (by linarith [t.2]) z (by positivity)
  have i : (a^2)^2*(l/140-9/19600) ≤ (r ^ 2)^2*(-log (r ^ 2)/140-9/19600) :=
    mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) q 2) (by linarith [t.1]) (by linarith)
      (by positivity)
  unfold approximation at *
  exact ⟨⟨by linarith only [q,j,hi,e],by linarith only [v,i,lo]⟩,by linarith only [hi,e]⟩

/-- The complete single-muon polarization contribution in units (α/π)².
The signed truncation error is below 2.5 ppb of this contribution. -/
theorem muon_coefficient (h : r ∈ Icc (0.00483633159 : ℝ) 0.00483633181) :
    lepton (r ^ 2) ∈ Icc 0.000000519738652 0.000000519738701 ∧
    approximation (r ^ 2) - lepton (r ^ 2) < 0.0000000025 * lepton (r ^ 2) := by
  obtain ⟨⟨l,u⟩,e⟩ := numerical h (by norm_num) (by norm_num) (mu_log h) (by norm_num)
  exact ⟨⟨by linarith only [l],by linarith only [u]⟩,by linarith only [l,e]⟩

/-- Central muon mass ratio with a separate truncation enclosure. -/
theorem muon_central :
    lepton (0.00483633170^2) ∈ Icc 0.0000005197386757 0.0000005197386771 := by
  obtain ⟨⟨l,u⟩,_⟩ := numerical (r := 0.00483633170) (a := 0.00483633170) (b := 0.00483633170)
    (by norm_num [mem_Icc]) (by norm_num) (by norm_num) (mu_log (by norm_num [mem_Icc]))
    (by norm_num)
  exact ⟨by linarith only [l],by linarith only [u]⟩

/-- The corresponding tau polarization contribution, for the 2022 inputs. -/
theorem tau_coefficient (h : r ∈ Icc (0.000287566 : ℝ) 0.000287604) :
    lepton (r ^ 2) ∈ Icc 0.00000000183764 0.00000000183814 := by
  obtain ⟨⟨l,u⟩,_⟩ := numerical h (by norm_num) (by norm_num) (tau_log h) (by norm_num)
  exact ⟨by linarith only [l],by linarith only [u]⟩

end Zitter.ElectronLoop
