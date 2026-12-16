/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenStandard

/-!
# Forward and inverse tests with laboratory coupling as input

Use the unreduced Planck energy as a trial cutoff. The lepton windows
enter the inverse test only. The two forward results fix the coupling
before solving and require no input lepton mass.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {I s T : ℝ} {n : ℤ} {W H M J : ℝ → ℝ}

private theorem lab_range (hi : I ∈ Icc 137.035999 137.03601) :
    3 * π * I ∈ Ioo 1291.53386 1291.53397 := by
  have hp : 0 < I := by linarith [hi.1]
  have hl := mul_le_mul pi_gt_d20.le hi.1 (by norm_num) pi_pos.le
  have hu := mul_le_mul pi_lt_d20.le hi.2 hp.le (by norm_num)
  constructor <;> linarith

private theorem between {k : ℤ} (hs : 0 < s) (hl : (k : ℝ) * s < (n : ℝ) * s)
    (hh : (n : ℝ) * s < ((k : ℝ) + 1) * s) : False := by
  have h1 := lt_of_mul_lt_mul_right hl hs.le
  have h2 := lt_of_mul_lt_mul_right hh hs.le
  norm_cast at h1 h2
  omega

/-- No integer multiplier of the input laboratory coupling reproduces
any of the three broad Planck-to-lepton intervals. Each lepton is tested
individually in the one-active-species model. An interaction multiplier
changes the low-energy coupling itself, never the number of species. -/
theorem screen_integer_test (g : RunningGap T W H M J)
    (hi : I ∈ Icc 137.035999 137.03601) (hn : (n : ℝ) * s = 3 * π * I)
    (hw : W (exp T) = s - T ∨ W (exp T) = logScreen s (exp T) ∨ W (exp T) = s - vpLog (exp T))
    (ht : T ∈ Icc 103 103.08 ∨ T ∈ Icc 92.38 92.41 ∨ T ∈ Icc 86.73 86.76) : False := by
  have h86 : 86 ≤ T := by
    rcases ht with h | h | h <;> linarith [h.1]
  obtain ⟨hl, hu⟩ := lab_range hi
  have hb : s - T ∈ Ioo 4.71 4.72 ∨ s - T ∈ Ioo 3.04 3.05 := by
    rcases or_assoc.mpr hw with h | h
    · have he := g.zero_offset h86 h
      exact Or.inl ⟨by linarith [he.1], by linarith [he.2]⟩
    · obtain ⟨h1, h2⟩ := (g.endpoint h86).1
      obtain ⟨h3, h4⟩ := vp_shift (exp_pos T)
      rw [log_exp] at h3 h4
      have e := screen_tail (t := T) (by linarith)
      exact Or.inr ⟨by linarith, by linarith⟩
  have hp : 0 < s := by rcases hb with h | h <;> linarith [h.1]
  rcases ht with ⟨ht, hh⟩ | ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact between (n := n) (k := 11) hp (by norm_num; linarith) (by norm_num; linarith)
    · exact between (n := n) (k := 12) hp (by norm_num; linarith) (by norm_num; linarith)
  · apply between (n := n) (k := 13) hp <;>
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> norm_num <;> linarith
  · apply between (n := n) (k := 14) hp <;>
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> norm_num <;> linarith

/-- Forward prediction for each of the two smooth prescriptions.
For the laboratory value and the illustrative factor twelve this
constructs actual solutions inside the quoted hierarchy windows. -/
theorem screen_forward (hs : 107 ≤ s) :
    (∃ T M J, RunningGap T (logScreen s) logSlope M J ∧ M 0 = 1 ∧
      T ∈ Ioo (s - 4.713486828001) (s - 4.71348682572)) ∧
    ∃ T M J, RunningGap T (fun x => s - vpLog x) vpSlope M J ∧ M 0 = 1 ∧
      T ∈ Ioo (s + 5 / 3 - 4.713486828001) (s + 5 / 3 - 4.71348682572) := by
  obtain ⟨t, ht, m, j, p, h1⟩ := log_screen_exists hs
  obtain ⟨u, hu, a, b, q, h2⟩ := vp_screen_exists hs
  obtain ⟨e1, e2⟩ := p.zero_offset (s := s) ht.1.le (Or.inr rfl)
  obtain ⟨f1, f2⟩ := q.vp_offset hu.1.le
  exact ⟨⟨t, m, j, p, h1, by linarith, by linarith⟩,
    ⟨u, a, b, q, h2, by linarith, by linarith⟩⟩

/-- With both interactions fixed at the same given coupling the following
intervals apply to every positive solution, including the constructed ones. -/
private theorem dual_forward {S : ℝ} {U V : ℝ → ℝ} (hs : 107 ≤ s)
    (p : RunningGap T (logScreen s) logSlope M J)
    (q : RunningGap S (fun x => s - vpLog x) vpSlope U V) :
    s - T ∈ Ioo 4.71348682572 4.713486828001 ∧
    s + 5 / 3 - S ∈ Ioo 4.71348682572 4.713486828001 :=
  ⟨p.zero_offset (screen_long hs p (Or.inl rfl)).le (Or.inr rfl),
    q.vp_offset (screen_long hs q (Or.inr rfl)).le⟩

/-- At the laboratory input both prescriptions would require a squared
hierarchy with log greater than 1286. The electron input is below 104. -/
theorem screen_laboratory {S : ℝ} {U V : ℝ → ℝ} (hi : I ∈ Icc 137.035999 137.03601)
    (he : s = 3 * π * I) (p : RunningGap T (logScreen s) logSlope M J)
    (q : RunningGap S (fun x => s - vpLog x) vpSlope U V) :
    T ∈ Ioo 1286.82 1286.83 ∧ S ∈ Ioo 1288.48 1288.49 := by
  obtain ⟨hl, hu⟩ := lab_range hi
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := dual_forward (by linarith : 107 ≤ s) p q
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- At twelve times the input, the regulated and massive one-loop predictions
straddle the electron hierarchy. Neither enters its interval. -/
theorem screen_twelve {S : ℝ} {U V : ℝ → ℝ} (hi : I ∈ Icc 137.035999 137.03601)
    (he : 12 * s = 3 * π * I) (p : RunningGap T (logScreen s) logSlope M J)
    (q : RunningGap S (fun x => s - vpLog x) vpSlope U V) :
    T ∈ Ioo 102.9143 102.9144 ∧ S ∈ Ioo 104.581 104.5811 := by
  obtain ⟨hl, hu⟩ := lab_range hi
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := dual_forward (by linarith : 107 ≤ s) p q
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end Zitter.MassScale
