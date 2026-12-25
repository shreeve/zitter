/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenLine

/-!
# Two bounds on the magnitude of the rotation
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

/-- A shape-independent angular estimate. Its leading constant cannot
be discarded when the matched charge is small. -/
theorem Channel.circular_excess (h : Channel (-n) 1 E V P Q) (l : Regular P Q)
    (p : ∀ r, 0 < r → 0 < P r ∧ Q r ≤ P r)
    (v : ∀ r, 0 < r → V r ≤ 0) (hn : 2 ≤ n)
    (hs : 0 < s) (hu : s ≤ 1 / 2) (a : E = root s) (hr : 0 < r) :
    Q r / P r - ratio s ≤ (n - 1 / 2) / r := by
  let c := n - 1 / 2
  let Y := fun x => ratio s + c / x
  have t : Tendsto Y atTop (𝓝 (ratio s)) := by
    simpa using! ((tendsto_const_nhds (x := c)).div_atTop
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).const_add (ratio s)
  have u : Tendsto (fun x => Q x - Y x * P x) atTop (𝓝 0) := by
    simpa using! l.rightQ.sub (t.mul l.rightP)
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt Y (-c / x ^ 2) x := by
    simpa only [zero_mul,mul_one,zero_sub] using!
      (((hasDerivAt_const x c).div (hasDerivAt_id' x) hx.ne').const_add (ratio s))
  rcases le_total r c with b|b
  · exact le_trans (sub_le_self _ (ratio_pos hs).le)
      (((div_le_one (p r hr).1).mpr (p r hr).2).trans ((one_le_div hr).mpr b))
  rw [sub_le_iff_le_add',div_le_iff₀ (p r hr).1]
  apply sub_nonpos.mp
  apply right_wall hr u (fun _ hx => h.line_step hx (d _ hx))
  intro x hx w
  have i := hr.trans_le hx
  have j := circular_line hn (show c = n - 1 / 2 from rfl) (b.trans hx) hs hu (v x i)
  rw [a]
  exact add_nonneg (mul_nonneg j.1 w.le) (mul_nonneg j.2 (p x i).1.le)

/-- On this interval sine of twice the angle controls the ratio
itself with no loss factor. -/
theorem ratio_lipschitz (ha : 0 < a) (hb : a ≤ 1 / 2) (hc : 0 < b) (hd : b ≤ 1 / 2)
    (l : ratio a ≤ ratio b) : ratio b - ratio a ≤ b - a := by
  let p := ratio a
  let q := ratio b
  have u : p ≤ 1 / 3 := (half_angle ha hb).2
  have v : q ≤ 1 / 3 := (half_angle hc hd).2
  have i : 0 < p := ratio_pos ha
  have j : 0 < q := ratio_pos hc
  have y : 2 * (1 - p * q) ≥ (1 + p ^ 2) * (1 + q ^ 2) := by
    have o : 1 + p ^ 2 ≤ 10 / 9 := by nlinarith only [i,u]
    have a₁ : 1 + q ^ 2 ≤ 10 / 9 := by nlinarith only [j,v]
    linarith only [mul_le_mul u v j.le (by norm_num),mul_le_mul o a₁ (by positivity) (by norm_num)]
  have e : (b - a) * ((1 + p ^ 2) * (1 + q ^ 2)) =
      (q - p) * (2 * (1 - p * q)) := by
    unfold p q
    linear_combination (1 + ratio a ^ 2) * ratio_double hc (by linarith only [hd] : b < 1) -
      (1 + ratio b ^ 2) * ratio_double ha (by linarith only [hb] : a < 1)
  change q - p ≤ _
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1 + p ^ 2) * (1 + q ^ 2))
  rw [e]
  exact mul_le_mul_of_nonneg_left y (sub_nonneg.mpr l)

theorem ForceBand.displacement (v : ForceBand Z z V) (hn : 2 ≤ n)
    (h : Channel (-n) 1 E V A D) (l : Regular A D)
    (p : ∀ r, 0 < r → 0 < A r ∧ D r ≤ A r ∧ 0 ≤ D r)
    (a : E = root (q / n)) (i : 0 < q) (j : q ≤ Z) (hr : 0 < r)
    (g : ratio (q / n) ≤ D r / A r) :
    let u := D r / A r
    let t := ratio (q / n)
    let d := turnRatio u t
    0 ≤ t ∧ t ≤ u ∧ u ≤ 1 / 3 ∧ 0 ≤ d ∧ d ≤ (Z - q) / n ∧ d ≤ (n - 1 / 2) / r := by
  intro u t d
  have np : 0 < n := by linarith
  have b := div_pos i np
  have t₀ := div_pos v.pos np
  have t₁ : Z / n ≤ 1 / 2 := (div_le_iff₀ np).mpr (by linarith only [v.subcritical,hn])
  have t₂ := (div_le_div_of_nonneg_right j np.le).trans t₁
  have f (x : ℝ) (hx : 0 < x) := And.intro (p x hx).1 (p x hx).2.2
  have c : u ≤ ratio (Z / n) := v.upper np h l f t₀ (by linarith only [t₁])
    (mul_div_cancel₀ _ np.ne') hr
  have y := ratio_lipschitz b t₂ t₀ t₁ (g.trans c)
  have t₃ : 0 ≤ t := (ratio_pos b).le
  have u₀ := t₃.trans g
  have w : d ≤ u - t := div_le_self (sub_nonneg.mpr g)
    (le_add_of_nonneg_right (mul_nonneg u₀ t₃))
  rw [sub_div]
  refine ⟨t₃,g,c.trans (half_angle t₀ t₁).2,div_nonneg (sub_nonneg.mpr g) (by positivity),
    w.trans ((sub_le_sub c le_rfl).trans y), w.trans ?_⟩
  exact h.circular_excess l (fun _ b => ⟨(p _ b).1,(p _ b).2.1⟩) (fun _ b => (v.box _ b).2)
    hn b t₂ a hr

end Zitter.BoundElectron
