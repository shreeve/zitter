/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRms

/-!
# Both radial components grow relative to the reference Coulomb wave
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r : ℝ} {V W : ℝ → ℝ} {a b : Orbital}

theorem Fits.upper_log (f : Fits m z V a) (hr : 0 < r) :
    (root z / r - m * z) * a.P r ≤ a.P r / r - (m + a.E - V r) * a.Q r := by
  have hm := f.mass
  have hz := f.charge
  have hu := f.subcritical
  have p := f.pos r hr
  have q := f.small_pos hr
  obtain ⟨hl, w, e⟩ := matched_spec f.energy f.bound
  have h := f.radial
  rw [e] at h
  have t := (h.ratio_bound f.regular f.source f.pos hm hl w hr).2
  have i : matched m a.E ≤ z := by
    have d := f.floor
    rw [e] at d
    have j := (mul_le_mul_iff_right₀ hm).mp d
    nlinarith [root_sq hl w, root_sq hz hu, root_pos hz hu]
  have u : (m + a.E) * a.Q r ≤ m * z * a.P r := by
    refine le_trans (mul_le_mul_of_nonneg_left t (by linarith [f.energy])) ?_
    calc
      _ = m * matched m a.E * a.P r := by
        linear_combination a.P r * ratio (matched m a.E) * e +
          m * a.P r * ratio_right (matched m a.E)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i hm.le) p.le
  have j := mul_le_mul_of_nonneg_left (f.lower _ hr).2 hz.le
  have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp (f.bounds _ hr).1) q.le
  field_simp
  linarith only [mul_le_mul_of_nonneg_right u hr.le, j, v,
    congrArg (· * a.P r) (ratio_left hz hu)]

theorem Fits.lower_log (f : Fits m z V a) (hr : 0 < r) :
    (root z / r - m * z) * a.Q r ≤ (a.E - m - V r) * a.P r - a.Q r / r := by
  have i := f.radial.component_monotone f.regular f.source f.concave f.pos f.energy f.bound
  have t := (f.radial.lower r hr).fun_div (f.radial.upper r hr) (f.pos r hr).ne'
  have w := i.derivWithin_nonneg (x := r)
  rw [derivWithin_of_isOpen isOpen_Ioi hr, t.deriv] at w
  have k := (le_div_iff₀ (sq_pos_of_pos (f.pos r hr))).mp w
  apply le_of_mul_le_mul_right _ (f.pos r hr)
  linarith only [k, mul_le_mul_of_nonneg_right (f.upper_log hr) (f.small_pos hr).le]

theorem Fits.mixed_log (f : Fits m z V a) (g : Fits m z W b) (hr : 0 < r) :
    HasDerivAt (mixed a b) (deriv (mixed a b) r) r ∧
    2 * (root z / r - m * z) * mixed a b r ≤ deriv (mixed a b) r := by
  have d := ((f.radial.upper r hr).mul (g.radial.upper r hr)).fun_add
    ((f.radial.lower r hr).mul (g.radial.lower r hr))
  have l : HasDerivAt (mixed a b) _ r := d
  rw [l.deriv]
  refine ⟨l, ?_⟩
  unfold mixed
  linarith only [mul_le_mul_of_nonneg_right (f.upper_log hr) (g.pos r hr).le,
    mul_le_mul_of_nonneg_right (g.upper_log hr) (f.pos r hr).le,
    mul_le_mul_of_nonneg_right (f.lower_log hr) (g.small_pos hr).le,
    mul_le_mul_of_nonneg_right (g.lower_log hr) (f.small_pos hr).le]

end Zitter.BoundElectron
