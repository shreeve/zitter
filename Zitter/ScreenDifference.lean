/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenTransport

/-!
# Cancellation at matched distances from the cutoff

The coefficient b(w, h) = (w-h)/w² is decreasing as a function of w
when h = 1 and w ≥ 4. In the chosen order of the endpoints this
removes a possible error proportional to the unknown endpoint gap.
Only an exponentially small correction from incomplete screening remains.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {a b c d e f g u v r : ℝ}

private theorem weight_difference (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hc : 1 - 6 * e ≤ c) (hd : d ≤ 1) (he : e ∈ Icc 0 1) (hw : b ≤ a + 6 * e) :
    ((a - c) / a ^ 2 - (b - d) / b ^ 2) * (a * b) ≤ 24 * e := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have h1 : 0 ≤ 1 - 1 / a - 1 / b := by
    linarith [one_div_le_one_div_of_le (by norm_num) ha,
      one_div_le_one_div_of_le (by norm_num) hb]
  have h2 : 1 - 1 / a - 1 / b ≤ 1 := by
    linarith [show 0 ≤ 1 / a by positivity, show 0 ≤ 1 / b by positivity]
  have h3 : b / a ≤ 3 := (div_le_iff₀ pa).mpr (by linarith [he.2])
  have hh : ((a - c) / a ^ 2 - (b - d) / b ^ 2) * (a * b) =
      (b - a) * (1 - 1 / a - 1 / b) + (1 - c) * (b / a) - (1 - d) * (a / b) := by
    field_simp
    ring
  rw [hh]
  have h := mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) he.1
  linarith only [mul_le_mul (show b - a ≤ 6 * e by linarith) h2 h1 h,
    mul_le_mul (show 1 - c ≤ 6 * e by linarith) h3 (by positivity) h,
    mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ a / b by positivity)]

private theorem flux_difference (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : 1 - 6 * e ≤ c) (hd : d ≤ 1)
    (he : e ∈ Icc 0 1) (hw : b ≤ a + 6 * e) (hf : f ≤ 1) (hg : 1 - 6 * e ≤ g)
    (hu : u ∈ Icc 0 a) (hv : v ∈ Icc 0 b) :
    (u - v) + (fluxRate a c f u - fluxRate b d g v) ≤
      ((a - c) / a ^ 2 * u + (b - d) / b ^ 2 * v) * (u - v) + 40 * e := by
  have h : ((a - c) / a ^ 2 - (b - d) / b ^ 2) * (u * v) ≤ 24 * e := by
    rcases le_total 0 ((a - c) / a ^ 2 - (b - d) / b ^ 2) with h | h
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul hu.2 hv.2 hv.1 (by linarith)) h).trans
        (weight_difference ha hb hc hd he hw)
    · exact (mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg hu.1 hv.1)).trans
        (mul_nonneg (by norm_num) he.1)
  unfold fluxRate
  linarith only [h, hf, hg, he.1]

private theorem flux_coefficient (ha : 4 ≤ a) (hc : 0 ≤ c)
    (hu : u ∈ Icc 0 a) (hr : r + 4 ≤ a) (hl : 12 ≤ a → u ≤ 3) :
    (a - c) / a ^ 2 * u ≤ 1 ∧ (8 ≤ r → (a - c) / a ^ 2 * u ≤ 3 / (r + 4)) := by
  have hp : 0 < a := by linarith
  have h : (a - c) / a ^ 2 * u ≤ u / a := by
    field_simp
    linarith [mul_nonneg hc hu.1]
  refine ⟨h.trans ((div_le_one hp).mpr hu.2), ?_⟩
  intro hx
  exact h.trans (div_le_div₀ (by norm_num) (hl (by linarith)) (by linarith) hr)

/-- The weighted derivative used for the early and late comparison.
Only one sign of the endpoint order is used in the proof. -/
theorem screen_difference {t : ℝ}
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : 0 ≤ c) (hd : d ≤ 1)
    (hd0 : 0 ≤ d) (hf : f ≤ 1) (ht : 0 ≤ t)
    (hw : b ≤ a + 6 / exp t) (hc' : 1 - 6 / exp t ≤ c) (hg : 1 - 6 / exp t ≤ g)
    (hu : u ∈ Icc 0 a) (hv : v ∈ Icc 0 b)
    (hr : r + 4 ≤ a) (hs : r + 4 ≤ b)
    (hi : 12 ≤ a → u ≤ 3) (hj : 12 ≤ b → v ≤ 3)
    (hp : 0 < exp t * (u - v)) :
    let D := exp t * (u - v)
    let G := exp t * ((u - v) + (fluxRate a c f u - fluxRate b d g v))
    G ≤ 2 * D + 40 ∧ (8 ≤ r → G ≤ 6 / (r + 4) * D + 40) := by
  intro D G
  let B := (a - c) / a ^ 2 * u + (b - d) / b ^ 2 * v
  have h : G ≤ B * D + 40 := by
    have he : 1 / exp t ∈ Icc 0 1 :=
      ⟨by positivity, (div_le_one (exp_pos t)).mpr (one_le_exp ht)⟩
    have h6 : 6 / exp t = 6 * (1 / exp t) := by ring
    rw [h6] at hw hc' hg
    have h1 := mul_le_mul_of_nonneg_left (flux_difference ha hb hc' hd he hw hf hg hu hv)
      (exp_pos t).le
    unfold G D B
    refine h1.trans_eq ?_
    field_simp
  have h1 := flux_coefficient ha hc hu hr hi
  have h2 := flux_coefficient hb hd0 hv hs hj
  constructor
  · have h3 : B ≤ 2 := by unfold B; linarith [h1.1, h2.1]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right h3 hp.le) le_rfl)
  · intro hx
    have h3 : B ≤ 6 / (r + 4) :=
      (add_le_add (h1.2 hx) (h2.2 hx)).trans_eq (by ring)
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right h3 hp.le) le_rfl)

end Zitter.MassScale
