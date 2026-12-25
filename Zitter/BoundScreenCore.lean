/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundUpperTrial

/-!
# Boundary signs for the upper comparison in a screened field
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

/-- At the center the angular change can be bounded using only the
difference between the core and the charge inferred from the upper level. -/
theorem screen_core_sign (hk : 1 ≤ k) (h : q ≤ Z) (hz : Z < 1)
    (hg : 0 < g) (hb : 0 < b) (hc : 0 < c) (i : (g + k) * b = q * c) :
    let m := (Z - q) / (k + 1)
    k * (1 + (-(c / b)) * -m) + Z * (-(c / b) - -m) < 0 := by
  intro m
  have hp : 0 < k + 1 := by linarith only [hk]
  have bc : b < c := by
    linarith only [i,mul_lt_mul_of_pos_right (h.trans_lt hz) hc,
      mul_pos hg hb,mul_le_mul_of_nonneg_right hk hb.le]
  have w : Z * b ≤ c := by linarith only [bc,mul_lt_mul_of_pos_right hz hb]
  have u : 0 ≤ m := div_nonneg (sub_nonneg.mpr h) hp.le
  have a := mul_le_mul_of_nonneg_left w u
  have z : m * (k + 1) = Z - q := div_mul_cancel₀ _ hp.ne'
  apply lt_of_mul_lt_mul_right _ hb.le
  rw [zero_mul]
  field_simp
  linarith only [a,congrArg (· * c) z,i,mul_pos hg hb]

theorem ForceBand.inner {C : ℝ} (v : ForceBand Z z V)
    (core : Tendsto (effective V) (𝓝[>] 0) (𝓝 C)) (hk : 1 ≤ k) (he : 0 ≤ e)
    (hm : k * (1 + x * -a) + C * (x - -a) < 0) (hx : x < 0)
    (h : Tendsto F (𝓝[>] 0) (𝓝 x)) (u : ∀ᶠ r in 𝓝[>] 0, -a ≤ G r)
    (p : ∀ r, 0 < r → 0 < 1 + F r * G r) :
    ∀ᶠ r in 𝓝[>] 0, k / r + (1 + e - V r) * turnRatio (F r) (G r) ≤ 0 := by
  let S := angularScale 1 e V
  have t : Tendsto S (𝓝[>] 0) (𝓝 C) := by
    have l : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [S,angularScale,mul_zero,zero_add] using! (l.const_mul (1 + e)).add core
  have j := ((h.mul_const (-a)).const_add 1).const_mul k
  have b := j.add (t.mul (h.sub_const (-a)))
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds hx),
    b.eventually (gt_mem_nhds hm),u] with r hr y l ur
  change 0 < r at hr
  change F r < 0 at y
  change k * (1 + F r * -a) + S r * (F r - -a) < 0 at l
  have i : 0 ≤ S r := by
    unfold S
    rw [angularScale_eq]
    exact mul_nonneg (by linarith only [he,(v.box _ hr).2]) hr.le
  have m := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ur)
    (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hk) y.le).trans i))
  have c : k + S r * turnRatio (F r) (G r) ≤ 0 := by
    rw [turnRatio,← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ (p r hr)]
    linarith only [m,l]
  unfold S at c
  rw [angularScale_eq] at c
  apply nonpos_of_mul_nonpos_left _ hr
  rw [add_mul,div_mul_cancel₀ _ hr.ne']
  linarith only [c]

theorem ForceBand.ends {C : ℝ} (v : ForceBand Z z V)
    (core : Tendsto (effective V) (𝓝[>] 0) (𝓝 C)) (hk : 1 ≤ k) (he : 0 ≤ e)
    (h : q ≤ C) (hc₀ : C < 1) (hg : 0 < g) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (i : (g + k) * b = q * c)
    (f : ∀ r, 0 < r → F r = (s * r - c) / (r + b))
    (u : ∀ᶠ r in 𝓝[>] 0, -((C - q) / (k + 1)) ≤ G r)
    (p : ∀ r, 0 < r → 0 < 1 + F r * G r ∧ F r ≤ turnRatio (F r) (G r)) :
    (∀ᶠ r in 𝓝[>] 0, k / r + (1 + e - V r) * turnRatio (F r) (G r) ≤ 0) ∧
    (∀ᶠ r in atTop, 0 ≤ k / r + (1 + e - V r) * turnRatio (F r) (G r)) := by
  have x : Tendsto F (𝓝[>] 0) (𝓝 (-(c / b))) := by
    have a : ContinuousAt (fun r => (s * r - c) / (r + b)) 0 := by
      fun_prop (disch := linarith)
    have t := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) a.tendsto
    simp only [mul_zero,zero_sub,zero_add,neg_div] at t
    exact t.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr using (f r hr).symm)
  refine ⟨v.inner core hk he (screen_core_sign hk h hc₀ hg hb hc i)
    (neg_neg_of_pos (div_pos hc hb)) x u (fun _ hr => (p _ hr).1),?_⟩
  filter_upwards [eventually_ge_atTop (c / s)] with r hr
  have rp := (div_pos hc hs).trans_le hr
  have a : 0 ≤ F r := by
    rw [f _ rp]
    exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀' hs).mp hr)) (by positivity)
  exact add_nonneg (div_nonneg (zero_le_one.trans hk) rp.le)
    (mul_nonneg (by linarith only [he,(v.box _ rp).2]) (a.trans (p _ rp).2))

end Zitter.BoundElectron
