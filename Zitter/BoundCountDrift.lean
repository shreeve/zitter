/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCountTurn

/-!
# The right derivative of a calibrated magnetic weight
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

def countDrift (s c x D v : ℝ) :=
  v * (s + x * c) + c * (s - 2 * D) ^ 2 - 4 * D * s * (1 - c + x * D)

def countForm (m E : ℝ) (V S C : ℝ → ℝ) (r : ℝ) :=
  let x := m * r
  let R := S r + x * C r
  4 / 3 * (1 / 2 + x / R - (S r ^ 2 + 2 * x * (r * (E - V r) - R)) / (2 * R ^ 2))

variable {m E z r v : ℝ} {V S C : ℝ → ℝ} {a : Orbital}

theorem countForm_right (hr : 0 < r) (dv : HasDerivWithinAt V v (Ici r) r)
    (e : S r ^ 2 + C r ^ 2 = 1) (p : 0 < S r + m * r * C r)
    {D : ℝ} (j : D = r * (E - V r) - (S r + m * r * C r))
    (ds : HasDerivAt S (2 * C r * (D / r)) r)
    (dc : HasDerivAt C (-2 * S r * (D / r)) r) :
    HasDerivWithinAt (countForm m E V S C)
      (4 / 3 * (m * countDrift (S r) (C r) (m * r) D (r ^ 2 * v) /
        (S r + m * r * C r) ^ 3)) (Ici r) r := by
  have t := hasDerivAt_id' r
  have x := t.const_mul m
  have R := ds.add (x.fun_mul dc)
  have d := (t.hasDerivWithinAt.fun_mul (dv.const_sub E)).sub R.hasDerivWithinAt
  refine (((((x.div R p.ne').hasDerivWithinAt.const_add (1 / 2)).sub
    (((ds.pow 2).hasDerivWithinAt.add
      ((x.const_mul 2).hasDerivWithinAt.fun_mul d)).div
      ((R.pow 2).hasDerivWithinAt.const_mul 2) (by change 2 * (S r + m * r * C r) ^ 2 ≠ 0
                                                   positivity))).const_mul (4 / 3)).congr_deriv ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, countDrift]
  subst D
  field_simp
  linear_combination -2 * m * r * S r * (r * (E - V r) - (S r + m * r * C r)) * e

theorem Fits.weight_form (f : Fits m z V a) (hr : 0 < r) :
    countWeight m V a r = countForm m a.E V (speed a.P a.Q) (fraction a.P a.Q) r := by
  have d := density_positive (f.pos _ hr) a.Q
  have k := (f.count_scale hr).1
  change _ = countForm m a.E V (fun s => flow a.P a.Q s / density a.P a.Q s)
    (fraction a.P a.Q) r
  simp only [countWeight, countLength, countSlope, countForm, fraction, ← mul_div_assoc,
    ← add_div, countScale] at k ⊢
  field_simp

end Zitter.BoundElectron
