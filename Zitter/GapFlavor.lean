/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapInteger

/-!
# A single cutoff for three positive mass profiles

Give each flavor its own constant coefficient, but share L and the
zero-source boundary. Input intervals are rounded outwards from the
three measured masses and the Planck energy. We test the spacings
of the coefficients that any such fit would require.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

/-- At a common Planck cutoff the fitted charged-lepton strengths
must increase by strictly decreasing amounts. Equal steps and equal
ratios of the strengths both fail. The excesses are in units of the
critical interaction. -/
theorem charged_spacing {L u v w a b c : ℝ} {M P N Q R S : ℝ → ℝ}
    (e : LadderGap (fun _ => a) L 0 M P) (m : LadderGap (fun _ => b) L 0 N Q)
    (t : LadderGap (fun _ => c) L 0 R S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : ∀ x ∈ Icc 0 L, 0 < M x) (hn : ∀ x ∈ Icc 0 L, 0 < N x)
    (hr : ∀ x ∈ Icc 0 L, 0 < R x)
    (hu : u ∈ Ioc 0 L) (hv : v ∈ Ioc 0 L) (hw : w ∈ Ioc 0 L)
    (eu : M u ^ 2 = u) (ev : N v ^ 2 = v) (ew : R w ^ 2 = w)
    (hs : L / u ∈ Icc (560 * 10 ^ 42) (580 * 10 ^ 42))
    (hv' : log L - log v ∈ Icc 92.38 92.41)
    (hw' : log L - log w ∈ Icc 86.73 86.76) :
    4 * a - 1 ∈ Ioo 0.0034591 0.0035504 ∧ 4 * b - 1 ∈ Ioo 0.004269 0.004391 ∧
    4 * c - 1 ∈ Ioo 0.004819 0.004964 ∧
    a < b ∧ b < c ∧ c - b < b - a ∧ a * c < b ^ 2 := by
  obtain ⟨e1, e2⟩ := e.electron_window ha hm hu eu hs
  obtain ⟨m1, m2⟩ := m.excess hb hn hv ev (by norm_num) hv'
  obtain ⟨t1, t2⟩ := t.excess hc hr hw ew (by norm_num) hw'
  have h1 : 4 * b - 1 ∈ Ioo 0.004269 0.004391 := by constructor <;> linarith
  have h2 : 4 * c - 1 ∈ Ioo 0.004819 0.004964 := by constructor <;> linarith
  have h3 : c - b < b - a := by linarith [h1.1, h2.2]
  refine ⟨⟨e1, e2⟩, h1, h2, by linarith, by linarith, h3, ?_⟩
  have ha' : 0 < a := by linarith
  nlinarith [mul_lt_mul_of_pos_left h3 ha', sq_nonneg (a - b)]

/-- Even with a freely chosen common unit, integer strengths must
already start above 2100 units for the lightest lepton. -/
theorem charged_integer_cost {a b c r : ℝ} {i j k : ℕ}
    (he : 4 * a - 1 ∈ Ioo 0.0034591 0.0035504)
    (hm : 4 * b - 1 ∈ Ioo 0.004269 0.004391)
    (ht : 4 * c - 1 ∈ Ioo 0.004819 0.004964) (hr : 0 < r)
    (ei : a = i * r) (ej : b = j * r) (ek : c = k * r) : 2100 < i := by
  have hkj : (j : ℝ) < k := by
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith [hm.2, ht.1]
  have hstep : (i : ℝ) + k < 2 * j := by
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith [he.2, hm.1, ht.2]
  norm_cast at hkj hstep
  have hlen : i + 2 ≤ j := by omega
  have hr' : 2 * r ≤ b - a := by
    have h : (i : ℝ) + 2 ≤ j := by exact_mod_cast hlen
    linarith [mul_le_mul_of_nonneg_right h hr.le]
  by_contra! hl
  have hi : (i : ℝ) ≤ 2100 := by exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_right hi hr.le, he.1, hm.2]

end Zitter.MassScale
