/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialCrossing
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Reading the length from the density of a charged sheet

The maximum absolute derivative of the logarithm of the density
is exactly twice the mass. A constant gain drops out. The distance
calibration remains explicit.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 4 → ℝ
variable {m q : ℝ} {u : ℝ → State}

private theorem axial_peak {x y : ℝ} (hm : 0 ≤ m) (he : x ^ 2 = y ^ 2) :
    |4 * m * x * y| = 2 * m * (x ^ 2 + y ^ 2) := by
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  linear_combination -4 * m ^ 2 * (x ^ 2 - y ^ 2) * he

/-- The length inferred from a static electrostatic sheet survives an
unknown positive density gain G. If the true coordinate is r times the
reported one, the maximum absolute log slope in the report is 2mr. -/
theorem axial_sheet_ruler (hm : 0 ≤ m) (hq : q ≠ 0) (h : 0 < u 0 0 ^ 2 + u 0 1 ^ 2)
    (d : ∀ y, HasDerivAt u (axialSheetFlow m q (u y)) y)
    {G r : ℝ} (hG : 0 < G) (hr : 0 < r) :
    IsGreatest (range fun z => |deriv
      (fun x => log (G * (u (r * x) 0 ^ 2 + u (r * x) 1 ^ 2))) z|) (2 * m * r) := by
  have p := axial_density_pos hm h d
  have rate (z) : |deriv (fun x => log (G * (u (r * x) 0 ^ 2 + u (r * x) 1 ^ 2))) z| =
      |4 * m * u (r * z) 0 * u (r * z) 1| * r / (u (r * z) 0 ^ 2 + u (r * z) 1 ^ 2) := by
    have a := (axial_density_deriv (d (r * z))).comp z ((hasDerivAt_id' z).const_mul r)
    have b := ((a.const_mul G).log (mul_pos hG (p (r * z))).ne').deriv
    simp only [Function.comp_def, mul_one] at b
    rw [b, mul_div_mul_left _ _ hG.ne', abs_div, abs_mul, abs_of_pos hr,
      abs_of_pos (p (r * z))]
  constructor
  · obtain ⟨z, hz⟩ := axial_sheet_crossing hm hq h d
    refine ⟨z / r, ?_⟩
    dsimp only
    rw [rate, mul_div_cancel₀ z hr.ne', axial_peak hm hz, div_eq_iff (p z).ne']
    ring
  rintro _ ⟨z, rfl⟩
  dsimp only
  rw [rate, div_le_iff₀ (p (r * z))]
  have e := axial_density_rate hm (u (r * z) 0) (u (r * z) 1)
  linarith only [mul_le_mul_of_nonneg_right e hr.le]

/-- Setting q to zero in the reduced ODE permits a constant density at
nonzero mass. This formal control has h = m and cannot represent h = -q A⁰
at q = 0. The Maxwell--Dirac reconstruction requires q ≠ 0. -/
theorem axial_sheet_uncharged (hm : 0 < m) :
    ∃ v : ℝ → State, (∀ y, HasDerivAt v (axialSheetFlow m 0 (v y)) y) ∧
      0 < v 0 0 ^ 2 + v 0 1 ^ 2 ∧
      ¬ IsGreatest (range fun z => |deriv (fun x => log (v x 0 ^ 2 + v x 1 ^ 2)) z|) (2 * m) := by
  refine ⟨fun _ => ![1, 0, m, 0], ?_, by norm_num, ?_⟩
  · intro y
    rw [(axial_flow_examples m one_ne_zero).2.1]
    exact hasDerivAt_const _ _
  intro h
  obtain ⟨z, hz⟩ := h.1
  simp only [deriv_const', abs_zero] at hz
  linarith only [hm, hz]

end Zitter.SelfField
