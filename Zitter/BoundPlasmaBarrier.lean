/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaLimit

/-!
# Comparison with inverse-radius slopes at zero binding
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


def rail (a : ℝ) (n : ℕ) (r : ℝ) := arctan (a / r) + n * π

def margin (k a : ℝ) := -a * (2 * a + 2 * k + 1)

theorem rail_step (a : ℝ) (n : ℕ) (hr : 0 < r) :
    HasDerivAt (rail a n) (-a / (r ^ 2 + a ^ 2)) r := by
  have d := (hasDerivAt_const r a).div (hasDerivAt_id' r) hr.ne'
  refine (((hasDerivAt_arctan _).comp r d).add_const _).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

theorem rail_above (hr : 0 < r) (i : |a| ≤ r) (j : 0 < margin k a)
    (w : -V r * r ^ 2 ≤ margin k a / 2) (n : ℕ) :
    phaseField k 1 V r (rail a n r) ≤ -a / (r ^ 2 + a ^ 2) := by
  have b : -V r * (r ^ 2 + a ^ 2) ≤ margin k a := by
    rcases le_total 0 (-V r) with y|y
    · have t := mul_le_mul_of_nonneg_left (sq_le_sq.mpr
        (i.trans (le_abs_self _))) y
      linarith only [t,w]
    exact (mul_nonpos_of_nonpos_of_nonneg y (by positivity)).trans j.le
  have t : phaseField k 1 V r (rail a n r) =
      2 * a * (a + k) / (r ^ 2 + a ^ 2) - V r := by
    rw [rail,shift_field,phaseField,show 1 - V r - cos (2 * arctan (a / r)) +
        k / r * sin (2 * arctan (a / r)) =
      1 - cos (2 * arctan (a / r)) + k / r * sin (2 * arctan (a / r)) - V r by ring,
      double_atan]
    field_simp
  rw [t,sub_eq_add_neg,add_comm,← le_sub_iff_add_le,← sub_div,le_div_iff₀ (by positivity)]
  unfold margin at b
  linarith only [b]

theorem Shot.fenced (f : Shot k 1 V F) (hr : 0 < r) (i : |a| ≤ r)
    (j : 0 < margin k a) (w : ∀ x, r ≤ x → -V x * x ^ 2 ≤ margin k a / 2)
    (p : F r ≤ rail a n r) (l : r ≤ s) : F s ≤ rail a n s := by
  have t := scalar_barrier (F := fun x => F x - rail a n x) (K := 2 + 2 * |k| / r) hr l
    (fun _ hx => (f.step _ hx).sub (rail_step a n hx)) (fun x hx => by
      have d := (abs_le.mp (phase_lip k 1 hr hx.1 V (F x) (rail a n x))).2
      linarith only [d,rail_above (hr.trans_le hx.1) (i.trans hx.1) j (w _ hx.1) n])
  exact sub_nonpos.mp (t.1 (sub_nonpos.mpr p))

theorem rail_limit (a : ℝ) (n : ℕ) : Tendsto (rail a n) atTop (𝓝 (n * π)) :=
  (zero_add ((n : ℝ) * π)) ▸ (tilt_limit a).add_const (n * π)

theorem Shot.excludes (f : Shot k 1 V F) (hr : 0 < r) (i : |a| ≤ r)
    (j : 0 < margin k a) (w : ∀ x, r ≤ x → -V x * x ^ 2 ≤ margin k a / 2)
    (p : F r ≤ rail a n r) : ¬ Binds k n V := by
  rintro ⟨e,G,g⟩
  have q := le_of_tendsto_of_tendsto g.far (rail_limit a n) (by
    filter_upwards [eventually_ge_atTop r] with x hx using
      (g.order f g.energy.2.le (hr.trans_le hx)).trans (f.fenced hr i j w p hx))
  linarith only [q,(edge_bounds g.energy).1]

end Zitter.BoundElectron.Parity
