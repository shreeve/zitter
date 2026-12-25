/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCircularOrigin

/-!
# Changing angular index while keeping the upper radial component
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- To change k to -(k+1) in the upper equation, add this multiple
of P to Q. The remaining error in the other equation is proportional
to the radial electric field. -/
def partnerRatio (k e : ℝ) (V P Q : ℝ → ℝ) (r : ℝ) :=
  Q r / P r + (2 * k + 1) / angularScale 1 e V r

theorem partner_increase (k e : ℝ) (V P Q : ℝ → ℝ)
    (h : 0 < angularScale 1 e V r) (hk : 1 ≤ k) :
    Q r / P r < partnerRatio k e V P Q r := by
  exact lt_add_of_pos_right _ (div_pos (by linarith) h)

theorem Channel.partner_slope (h : Channel k 1 e V P Q) (p : 0 < P r)
    (hr : 0 < r) (ht : 0 < angularScale 1 e V r)
    (a : HasDerivWithinAt V v (Ici r) r) :
    let y := partnerRatio k e V P Q r
    let u := (2 * k + 1) * r * v / angularScale 1 e V r ^ 2 / (1 + y ^ 2)
    HasDerivWithinAt (partnerRatio k e V P Q)
      ((1 + y ^ 2) * (e - V r + spinTurn (-(k+1)) r y + u)) (Ici r) r := by
  intro y u
  have d : HasDerivWithinAt (angularScale 1 e V) (1 + e - V r - v * r) (Ici r) r := by
    simp_rw [show angularScale 1 e V = fun x => (1 + e - V x) * x from
      funext (angularScale_eq _ _ _)]
    exact (((a.const_sub (1 + e)).mul
      (hasDerivAt_id' r).hasDerivWithinAt)).congr_deriv (by ring)
  refine ((h.ratio_slope hr p).hasDerivWithinAt.add
    ((hasDerivAt_const r (2 * k + 1)).hasDerivWithinAt.div d ht.ne')).congr_deriv ?_
  unfold u spinTurn
  rw [mul_add (1 + y ^ 2), mul_add (1 + y ^ 2),
    mul_div_cancel₀ _ (by positivity : 1 + y ^ 2 ≠ 0),
    mul_div_cancel₀ _ (by positivity : 1 + y ^ 2 ≠ 0)]
  unfold y partnerRatio
  rw [angularScale_eq] at ht ⊢
  have hd := pos_of_mul_pos_left ht hr.le
  field_simp
  ring

theorem Channel.partner_end (h : Channel k 1 e V P Q) (l : Regular P Q)
    (he : 0 < e) (v : Source V)
    (p : ∀ x, 0 < x → 0 < P x ∧ Q x ≤ P x ∧ (k < 0 → 0 ≤ Q x))
    {L : Filter ℝ} (u : ∀ᶠ x in L, 0 < x)
    (i : Tendsto A L (𝓝 0)) (j : Tendsto D L (𝓝 0))
    (t : Tendsto (fun x => A x ^ 2 / x) L (𝓝 0)) :
    Tendsto (fun r => partnerRatio k e V P Q r * A r ^ 2) L (𝓝 0) := by
  have a := scale_limit_zero u t he v
  have b := h.square_end l one_pos he.le v p u i j (fun _ => a)
  have c := ((i.mul j).sub b).add (a.const_mul (2 * k + 1))
  rw [zero_mul, sub_zero, mul_zero, add_zero] at c
  refine c.congr' ?_
  filter_upwards with r
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, partnerRatio]
  ring

end Zitter.BoundElectron
