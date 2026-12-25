/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCountUpper

/-!
# Finding the exact weight for a bound electron
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z r : ℝ} {V : ℝ → ℝ} {a : Orbital}

def countScale (m : ℝ) (a : Orbital) (r : ℝ) :=
  flow a.P a.Q r + m * r * balance a.P a.Q r

def countAux (m : ℝ) (a : Orbital) (r : ℝ) :=
  r * flow a.P a.Q r / (2 * countScale m a r)

def countLength (m : ℝ) (a : Orbital) (r : ℝ) :=
  m * r * density a.P a.Q r / countScale m a r

def countSlope (m : ℝ) (V : ℝ → ℝ) (a : Orbital) (r : ℝ) :=
  (flow a.P a.Q r ^ 2 + 2 * m * r * density a.P a.Q r *
    (r * (a.E - V r) * density a.P a.Q r - countScale m a r)) / (2 * countScale m a r ^ 2)

def countWeight (m : ℝ) (V : ℝ → ℝ) (a : Orbital) (r : ℝ) :=
  (4 / 3) * (1 / 2 + countLength m a r - countSlope m V a r)

theorem Fits.count_scale (f : Fits m z V a) (hr : 0 < r) :
    0 < countScale m a r ∧ flow a.P a.Q r ≤ countScale m a r ∧
      m * r * balance a.P a.Q r ≤ countScale m a r := by
  have p : 0 < flow a.P a.Q r := mul_pos (mul_pos two_pos (f.pos _ hr)) (f.small_pos hr)
  have q := mul_pos hr ((mul_pos f.energy (density_positive (f.pos r hr) a.Q)).trans_le
    (f.local_balance hr))
  rw [← mul_assoc, mul_comm r] at q
  exact ⟨add_pos p q, le_add_of_nonneg_right q.le, le_add_of_nonneg_left p.le⟩

theorem Fits.count_deriv (f : Fits m z V a) (hr : 0 < r) :
    HasDerivAt (countAux m a) (countSlope m V a r) r := by
  have p := f.radial.upper _ hr
  have q := f.radial.lower _ hr
  have t := (f.count_scale hr).1
  have d := (p.const_mul 2).mul q
  have e := (p.pow 2).sub (q.pow 2)
  refine ((((hasDerivAt_id' r).mul d).div
    ((d.add (((hasDerivAt_id' r).const_mul m).mul e)).const_mul 2)
    (mul_pos two_pos t).ne').congr_deriv ?_)
  simp only [countSlope, countScale, flow, balance, density, Pi.mul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at t ⊢
  field_simp
  ring

theorem Fits.count_exact (f : Fits m z V a) (hr : 0 < r) :
    countAux m a r ∈ Icc 0 (r / 2) ∧ 0 ≤ countLength m a r ∧
    countLength m a r ^ 2 = (1 - 2 * countAux m a r / r) ^ 2 +
      (2 * m * countAux m a r) ^ 2 ∧
    countLength m a r * density a.P a.Q r =
      (1 - 2 * countAux m a r / r) * balance a.P a.Q r +
        (2 * m * countAux m a r) * flow a.P a.Q r := by
  have k := f.count_scale hr
  have i := k.1
  have j := f.mass
  have d := density_positive (f.pos _ hr) a.Q
  have p : 0 < flow a.P a.Q r := mul_pos (mul_pos two_pos (f.pos _ hr)) (f.small_pos hr)
  have g : 1 - 2 * countAux m a r / r = m * r * balance a.P a.Q r / countScale m a r := by
    rw [countAux]
    field_simp
    unfold countScale
    ring
  rw [g, countAux, countLength]
  refine ⟨⟨by positivity, ?_⟩, by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith only [mul_le_mul_of_nonneg_left k.2.1 hr.le]
  · field_simp
    linear_combination -flow_square a.P a.Q r
  · field_simp
    linear_combination -flow_square a.P a.Q r

end Zitter.BoundElectron
