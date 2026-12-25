/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseClass

/-!
# No phase can stay bounded at the mass threshold
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

theorem phase_surge {c : ℝ} (p : 0 < c) (hr : 0 < r)
    (a : k ^ 2 / c ≤ r) (b : c ≤ effective V r) (x : ℝ) :
    c / 2 * r⁻¹ ≤ phaseField k 1 V r x := by
  have i := (div_le_iff₀ p).mp a
  rw [effective] at b
  rw [phaseField, cos_two_mul_eq_one_sub, sin_two_mul]
  field_simp
  apply le_of_mul_le_mul_left _ hr
  linarith only [i, mul_le_mul_of_nonneg_left b hr.le,
    sq_nonneg (2 * r * sin x + k * cos x), sq_nonneg (k * sin x),
    congrArg (k ^ 2 * ·) (sin_sq_add_cos_sq x)]

theorem phase_threshold (t : ∃ c : ℝ, 0 < c ∧ ∀ x, 1 ≤ x → c ≤ effective V x)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k 1 V r (F r)) r) :
    Tendsto F atTop atTop := by
  obtain ⟨c,hc,bc⟩ := t
  let R := max 1 (k ^ 2 / c)
  have p : 0 < R := one_pos.trans_le (le_max_left _ _)
  let G := fun x => F x - c / 2 * log x
  have g (x : ℝ) (hx : R ≤ x) :
      HasDerivAt G (phaseField k 1 V x (F x) - c / 2 * x⁻¹) x :=
    (d _ (p.trans_le hx)).sub ((Real.hasDerivAt_log (p.trans_le hx).ne').const_mul _)
  have i : MonotoneOn G (Ici R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun _ hx => (g _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (g _ (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have r : R ≤ x := interior_subset hx
    have l := p.trans_le r
    exact sub_nonneg.mpr (phase_surge hc l ((le_max_right _ _).trans r)
      (bc x ((le_max_left _ _).trans r)) _)
  have t : Tendsto (fun x => c / 2 * log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (half_pos hc)
  rw [tendsto_atTop]
  intro y
  filter_upwards [eventually_ge_atTop R, t.eventually (eventually_ge_atTop (y - G R))]
    with x hx j
  have b := i (mem_Ici.mpr le_rfl) hx hx
  change G R ≤ F x - c / 2 * log x at b
  linarith only [b, j]

theorem phase_below (t : ∃ c : ℝ, 0 < c ∧ ∀ x, 1 ≤ x → c ≤ effective V x) (he : E ≤ 1)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (u : ∀ r, 0 < r → F r ≤ π / 4) : E < 1 := by
  refine he.lt_of_ne ?_
  intro eq
  subst E
  obtain ⟨x, hx, j⟩ := ((eventually_gt_atTop 0).and
    ((phase_threshold t d).eventually (eventually_gt_atTop (π / 4)))).exists
  exact (u x hx).not_gt j

end Zitter.BoundElectron
