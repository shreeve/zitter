/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShooting

/-!
# Excluding the mass threshold without a spectral postulate
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E z r c : ℝ} {V y : ℝ → ℝ}

theorem positive_charge (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hz : 0 < μ.real univ) :
    0 < effective (shells μ) 1 := by
  rw [shell_charge]
  have p (R : ℝ≥0) : 0 < 1 / max 1 (R : ℝ) := by positivity
  have i : Integrable (fun R : ℝ≥0 => 1 / max 1 (R : ℝ)) μ := by
    simpa only [one_div] using shell_int μ one_pos
  apply (integral_pos_iff_support_of_nonneg (fun R => (p R).le) i).mpr
  have e : Function.support (fun R : ℝ≥0 => 1 / max 1 (R : ℝ)) = univ :=
    eq_univ_of_forall (fun R => (p R).ne')
  rw [e]
  exact ENNReal.toReal_pos_iff.mp hz |>.1

theorem threshold_growth (hm : 0 < m) (hr : 0 < r) (hc : 0 < c)
    (k : 1 / (m * c) ≤ r) (v : c ≤ effective V r) (x : ℝ) :
    c / 2 * r⁻¹ ≤ ratioField m m V r x := by
  have h := (div_le_iff₀ (mul_pos hm hc)).mp k
  have e : 0 < effective V r := hc.trans_le v
  rw [effective] at v e
  rw [ratioField]
  apply le_of_mul_le_mul_left _ (mul_pos hr hc)
  rw [show r * c * (c / 2 * r⁻¹) = c ^ 2 / 2 by field_simp]
  have t : r * c * (2 / r) = 2 * c := by field_simp
  rw [mul_add, mul_sub, ← mul_assoc _ (2 / r), t]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x), sq_nonneg (c - 2 * x),
    mul_le_mul_of_nonneg_right v hc.le, mul_nonneg (mul_pos e hc).le (sq_nonneg x)]

theorem ratio_below_mass (hm : 0 < m) (v : Source V) (hc : 0 < effective V 1)
    (e : E ≤ m) (u : ∀ r, 0 < r → y r ∈ Icc 0 (ratio z))
    (d : ∀ r, 0 < r → HasDerivAt y (ratioField m E V r (y r)) r) : E < m := by
  refine e.lt_of_ne ?_
  intro eq
  subst E
  let c := effective V 1
  let R := max 1 (1 / (m * c))
  have p : 0 < R := one_pos.trans_le (le_max_left _ _)
  let G := fun x => y x - c / 2 * log x
  have g (x : ℝ) (hx : R ≤ x) :
      HasDerivAt G (ratioField m m V x (y x) - c / 2 * x⁻¹) x :=
    (d _ (p.trans_le hx)).sub ((Real.hasDerivAt_log (p.trans_le hx).ne').const_mul _)
  have i : MonotoneOn G (Ici R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun _ hx => (g _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (g _ (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have r : R ≤ x := interior_subset hx
    have l := p.trans_le r
    exact sub_nonneg.mpr (threshold_growth hm l hc ((le_max_right _ _).trans r)
      (v.charge (mem_Ioi.mpr one_pos) l ((le_max_left _ _).trans r)) _)
  have t : Tendsto (fun x => c / 2 * log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (half_pos hc)
  obtain ⟨x, hx, lt⟩ := ((eventually_ge_atTop R).and (t.eventually
    (eventually_gt_atTop (ratio z - G R)))).exists
  have b := i (mem_Ici.mpr le_rfl) hx hx
  change G R ≤ y x - c / 2 * log x at b
  linarith only [b, lt, (u x (p.trans_le hx)).2]

end Zitter.BoundElectron
