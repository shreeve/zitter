/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapPhase

/-!
# Bounding the accumulated nonlinear phase delay

The comparison uses an explicit primitive for the exponential
tail of a squared linear function in log momentum.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {Y D : ℝ → ℝ} {u L a b c : ℝ}

/-- A nonnegative phase delay limits the cumulative phase advance. -/
theorem phase_advance (hu : 0 < u) (hy : ContinuousOn Y (Icc u L))
    (hd : ∀ x ∈ Ioo u L, HasDerivAt Y ((1 - D x) / x) x)
    (hp : ∀ x ∈ Ioo u L, 0 ≤ D x) (x : ℝ) (hx : x ∈ Icc u L) :
    Y x ≤ Y u + (log x - log u) := by
  have hm : AntitoneOn (fun t => Y t - log t) (Icc u L) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => (1 - D t) / t - t⁻¹)
      (convex_Icc _ _) (hy.sub (continuousOn_id.log (fun _ h => (hu.trans_le h.1).ne')))
    · rw [interior_Icc]
      exact fun t h => ((hd t h).sub (hasDerivAt_log (hu.trans h.1).ne')).hasDerivWithinAt
    · rw [interior_Icc]
      intro t h
      have ht := hu.trans h.1
      rw [← one_div, ← sub_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hp t h]) ht.le
  linarith [hm ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1]

/-- An envelope a u/x times a log-linear square controls the full
delay with an explicit finite constant independent of L/u. -/
theorem phase_delay (hu : u ∈ Ioc 0 L) (hy : ContinuousOn Y (Icc u L))
    (hd : ∀ x ∈ Ioo u L, HasDerivAt Y ((1 - D x) / x) x) (ha : 0 ≤ a)
    (hs : ∀ x ∈ Ioo u L, D x ≤ a * (u / x) * (b + c * (log x - log u)) ^ 2) :
    log L - log u ≤ Y L - Y u + a * (b ^ 2 + 2 * c * b + 2 * c ^ 2) := by
  let V (x : ℝ) := b + c * (log x - log u)
  let R (x : ℝ) := a * u / x * (V x ^ 2 + 2 * c * V x + 2 * c ^ 2)
  have hp := hu.1
  have hl := hp.trans_le hu.2
  have hdR (x : ℝ) (hx : x ∈ Ioo u L) :
      HasDerivAt R (-(a * (u / x) * V x ^ 2) / x) x := by
    have hx' := hp.trans hx.1
    have dv : HasDerivAt V (c * x⁻¹) x :=
      (((hasDerivAt_log hx'.ne').sub_const (log u)).const_mul c).const_add b
    have du := (hasDerivAt_const x (a * u)).fun_div (hasDerivAt_id' x) hx'.ne'
    refine (du.fun_mul (((dv.fun_pow 2).add (dv.const_mul (2 * c))).add_const
      (2 * c ^ 2))).congr_deriv ?_
    dsimp
    field_simp
    ring
  have hm : MonotoneOn (fun t => Y t - log t - R t) (Icc u L) := by
    have clog := (continuousOn_id (s := Icc u L)).log
      (fun t ht => (hp.trans_le ht.1).ne')
    have cv : ContinuousOn V (Icc u L) :=
      continuousOn_const.add (continuousOn_const.mul (clog.sub continuousOn_const))
    have cr : ContinuousOn R (Icc u L) :=
      (continuousOn_const.div (continuousOn_id (s := Icc u L))
        (fun t ht => (hp.trans_le ht.1).ne')).mul
        (((cv.pow 2).add (continuousOn_const.mul cv)).add continuousOn_const)
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) ((hy.sub clog).sub cr)
      (f' := fun t => (1 - D t) / t - t⁻¹ - -(a * (u / t) * V t ^ 2) / t)
    · rw [interior_Icc]
      intro t ht
      have hlog := hasDerivAt_log (hp.trans ht.1).ne'
      exact (((hd t ht).sub hlog).sub (hdR t ht)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [← one_div, ← sub_div, ← sub_div]
      unfold V
      exact div_nonneg (by linarith [hs t ht]) (hp.trans ht.1).le
  have h0 : R u = a * (b ^ 2 + 2 * c * b + 2 * c ^ 2) := by
    simp only [R, V, sub_self, mul_zero, add_zero]
    field_simp
  have hL : 0 ≤ R L := mul_nonneg (by positivity)
    (by nlinarith [sq_nonneg (V L + c), sq_nonneg c])
  linarith only [h0, hL, hm ⟨le_rfl, hu.2⟩ ⟨hu.2, le_rfl⟩ hu.2]

end Zitter.MassScale
