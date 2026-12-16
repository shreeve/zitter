/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LeptonRuler

/-!
# A scale-independent check of a proposed charged-lepton phase

Impose both Koide's coefficient 2/3 and the phase 2/9 radians in the cyclic
cosine form. We isolate the implication for mμ/mₑ without using a tau mass.
The numerical evidence is a separate input. All enclosures below are exact
rational inequalities, starting with the Taylor bound for sin(1/288).
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

private theorem phase_seed :
    0.99997588744258219 ≤ cos (1 / 144) ∧ cos (1 / 144) ≤ 0.99997588744258234 := by
  have hs := abs_le.mp (sin_bound (by norm_num : |(1:ℝ) / 288| ≤ 1))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 288)] at hs
  have l : 0.00347221524517599 ≤ sin (1 / 288) := by linarith only [hs.1]
  have u : sin (1 / 288) ≤ 0.00347221524518609 := by linarith only [hs.2]
  have p : 0 ≤ sin (1 / 288) := le_trans (by norm_num) l
  rw [show (1:ℝ) / 144 = 2 * (1 / 288) by norm_num, cos_two_mul_eq_one_sub]
  constructor
  · linarith only [pow_le_pow_left₀ p u 2]
  linarith only [pow_le_pow_left₀ (by norm_num) l 2]

private theorem double_step {x y l u a b : ℝ} (h : l ≤ cos x ∧ cos x ≤ u)
    (e : y = 2 * x) (hl : 0 ≤ l) (ha : a ≤ 2 * l ^ 2 - 1) (hb : 2 * u ^ 2 - 1 ≤ b) :
    a ≤ cos y ∧ cos y ≤ b := by
  rw [e, cos_two_mul]
  exact ⟨ha.trans (by gcongr; exact h.1),
    le_trans (by gcongr; exacts [hl.trans h.1, h.2]) hb⟩

private theorem phase_cosine :
    0.97541008538943022 ≤ cos (2 / 9) ∧ cos (2 / 9) ≤ 0.97541008538958586 := by
  have h₁ : 0.99990355093315961 ≤ cos (1 / 72) ∧ cos (1 / 72) ≤ 0.99990355093316022 :=
    double_step phase_seed (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ : 0.99961422233748342 ≤ cos (1 / 36) ∧ cos (1 / 36) ≤ 0.99961422233748587 :=
    double_step h₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ : 0.99845718699874347 ≤ cos (1 / 18) ∧ cos (1 / 18) ≤ 0.99845718699875327 :=
    double_step h₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₄ : 0.99383350853888757 ≤ cos (1 / 9) ∧ cos (1 / 9) ≤ 0.99383350853892672 :=
    double_step h₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact double_step h₄ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem phase_components :
    1.37943817163 ≤ √2 * cos (2 / 9) ∧ √2 * cos (2 / 9) ≤ 1.37943817164 ∧
    0.53986201192 ≤ √6 * sin (2 / 9) ∧ √6 * sin (2 / 9) ≤ 0.53986201193 := by
  obtain ⟨l, u⟩ := phase_cosine
  have hc : 0 ≤ cos (2 / 9) := le_trans (by norm_num) l
  have hs : 0 ≤ sin (2 / 9) := sin_nonneg_of_nonneg_of_le_pi (by norm_num)
    (by linarith [pi_gt_three])
  have h₁ := pow_le_pow_left₀ (by norm_num) l 2
  have h₂ := pow_le_pow_left₀ hc u 2
  have ha : 0 ≤ √2 * cos (2 / 9) := by positivity
  have hb : 0 ≤ √6 * sin (2 / 9) := by positivity
  have h := sin_sq_add_cos_sq (2 / 9)
  rw [← sq_le_sq₀ (by norm_num) ha, ← sq_le_sq₀ ha (by norm_num),
    ← sq_le_sq₀ (by norm_num) hb, ← sq_le_sq₀ hb (by norm_num),
    mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
  constructor
  · linarith only [h₁]
  refine ⟨by linarith only [h₂], ?_, ?_⟩ <;> linarith only [h₁,h₂,h]

/-- The two exact choices together predict a muon to electron mass ratio
in this interval for every positive overall multiplier. No tau input. -/
theorem fixed_phase_ratio {t : ℝ} (ht : 0 < t) :
    let A := √2 * cos (2 / 9)
    let B := √6 * sin (2 / 9)
    let e := t * (2 - A - B)
    let μ := t * (2 - A + B)
    0 < e ∧ 206.7703159 < μ ^ 2 / e ^ 2 ∧ μ ^ 2 / e ^ 2 < 206.7703161 := by
  obtain ⟨hl, hu, h₁, h₂⟩ := phase_components
  let p := 2 - √2 * cos (2 / 9) - √6 * sin (2 / 9)
  let q := 2 - √2 * cos (2 / 9) + √6 * sin (2 / 9)
  have lp : 0.08069981643 ≤ p := by unfold p; linarith
  have up : p ≤ 0.08069981645 := by unfold p; linarith
  have lq : 1.16042384028 ≤ q := by unfold q; linarith
  have uq : q ≤ 1.16042384030 := by unfold q; linarith
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) lp
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) lq
  change 0 < t * p ∧ 206.7703159 < (t * q) ^ 2 / (t * p) ^ 2 ∧
    (t * q) ^ 2 / (t * p) ^ 2 < 206.7703161
  rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]
  refine ⟨mul_pos ht hp, (lt_div_iff₀ (by positivity)).mpr ?_,
    (div_lt_iff₀ (by positivity)).mpr ?_⟩
  · linarith only [pow_le_pow_left₀ hp.le up 2, pow_le_pow_left₀ (by norm_num) lq 2]
  linarith only [pow_le_pow_left₀ (by norm_num) lp 2, pow_le_pow_left₀ hq.le uq 2]

/-- The necessary relative change in the ratio, in parts per million,
for any observation in the stated window. An overall change of scale
cancels. The window explicitly brackets the CODATA 2022 comparison. -/
theorem fixed_phase_shift {t R : ℝ} (ht : 0 < t)
    (hl : 206.76825 ≤ R) (hu : R ≤ 206.76831) :
    let A := √2 * cos (2 / 9)
    let B := √6 * sin (2 / 9)
    let e := t * (2 - A - B)
    let μ := t * (2 - A + B)
    let ppm := 1000000 * (1 - R / (μ ^ 2 / e ^ 2))
    9.7 < ppm ∧ ppm < 10 := by
  obtain ⟨_, h₁, h₂⟩ := fixed_phase_ratio ht
  dsimp only
  have hp := lt_trans (by norm_num : (0:ℝ) < 206.7703159) h₁
  have h₃ := (div_lt_iff₀ hp).mpr (show R < 0.9999903 * _ by linarith only [h₁, hu])
  have h₄ := (lt_div_iff₀ hp).mpr (show 0.99999 * _ < R by linarith only [h₂, hl])
  constructor <;> linarith only [h₃, h₄]

end Zitter.Spectroscopy
