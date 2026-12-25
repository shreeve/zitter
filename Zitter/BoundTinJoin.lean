/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinAux

/-!
# A comparison principle for exterior integration through a join
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {X T R : ℝ} {H G D : ℝ → ℝ}

theorem segment_bound (u : R ≤ X) (i : IntegrableOn D (Icc R X))
    (h : ∀ r ∈ Icc R X, ∃ y, HasDerivAt H y r ∧ -D r ≤ y) :
    H R ≤ H X + ∫ r in R..X, D r := by
  have d (r : ℝ) (hr : r ∈ Icc R X) :
      HasDerivAt H (deriv H r) r ∧ -D r ≤ deriv H r := by
    obtain ⟨_, s, b⟩ := h r hr
    rw [s.deriv]
    exact ⟨s, b⟩
  have a : (∫ r in R..X, -D r) ≤ H X - H R :=
    intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le u
      (fun _ hr => (d _ hr).1.continuousAt.continuousWithinAt)
      (fun _ hr => (d _ (Ioo_subset_Icc_self hr)).1.hasDerivWithinAt)
      i.neg (fun _ hr => (d _ (Ioo_subset_Icc_self hr)).2)
  rw [intervalIntegral.integral_neg] at a
  linarith

theorem joined_bound (u : R ≤ T) (i : IntegrableOn D (Ioi R))
    (h : ∀ r ∈ Icc R T, ∃ y, HasDerivAt H y r ∧ -D r ≤ y)
    (g : ∀ r, T ≤ r → ∃ y, HasDerivAt G y r ∧ -D r ≤ y)
    (e : H T ≤ G T) (d : Tendsto G atTop (𝓝 0)) :
    H R ≤ ∫ r in Ioi R, D r := by
  have j {a b : ℝ} (z : R ≤ a) : IntegrableOn D (Icc a b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact i.mono_set (fun _ ht => z.trans_lt ht.1)
  have l := (d.add (intervalIntegral_tendsto_integral_Ioi R i tendsto_id))
  rw [zero_add] at l
  apply ge_of_tendsto l
  filter_upwards [eventually_ge_atTop T] with x hx
  change H R ≤ G x + ∫ r in R..x, D r
  have a := segment_bound u (j le_rfl) h
  have b := segment_bound (H := G) hx (j u) (fun _ hr => g _ hr.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le u).mpr (j le_rfl))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr (j u))]
  linarith only [a, b, e]

/-- The substitution H/(1+JH) cancels a quadratic loss in H.
It suffices that -J' dominates the coefficient of that loss. -/
theorem quotient_lower {x c s : ℝ} (h : HasDerivAt H x R) (g : HasDerivAt G (-s) R)
    (p : 0 ≤ H R) (q : 0 ≤ G R) (nc : 0 ≤ c) (u : -c ≤ x + s * H R ^ 2) :
    ∃ y, HasDerivAt (fun r => H r / (1 + G r * H r)) y R ∧ -c ≤ y := by
  have b : 1 ≤ 1 + G R * H R := le_add_of_nonneg_right (mul_nonneg q p)
  have a : 0 < 1 + G R * H R := zero_lt_one.trans_le b
  refine ⟨_, h.fun_div ((g.mul h).const_add 1) a.ne', ?_⟩
  rw [le_div_iff₀ (sq_pos_of_pos a)]
  linarith only [u, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one b 2) nc]

end Zitter.BoundElectron
