/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarGlobal

/-!
# The electrostatic system for a fully aligned infinite sheet

The two real amplitudes occupy slots zero and two in quadrature.
The longitudinal coordinate is the independent variable. The
electric potential drops out of the density derivative.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 4 → ℝ
variable {m q s : ℝ} {u : ℝ → State}

/-- State (f, g, h, p) with Ψ = (f, 0, ig, 0), h = -q A⁰, p = h′.
The reduction to Maxwell--Dirac is checked in AxialSheet. -/
def axialSheetFlow (m q : ℝ) (z : State) : State :=
  ![(m + z 2) * z 1, (m - z 2) * z 0, z 3, q ^ 2 * (z 0 ^ 2 + z 1 ^ 2)]

/-- In the formal q = 0 system, h = m admits a constant state.
For q ≠ 0 the same state has strictly positive electric acceleration. -/
theorem axial_flow_examples (m : ℝ) (hq : q ≠ 0) :
    axialSheetFlow m q 0 = 0 ∧ axialSheetFlow m 0 ![1, 0, m, 0] = 0 ∧
    axialSheetFlow m q ![1, 0, m, 0] ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [axialSheetFlow]
  · funext i
    fin_cases i <;> simp [axialSheetFlow]
  intro h
  have e := congrFun h 3
  simp [axialSheetFlow, hq] at e

theorem axial_flow_smooth (m q : ℝ) : ContDiff ℝ 1 (axialSheetFlow m q) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 1 fun x : State => (m + x 2) * x 1
    fun_prop
  · change ContDiff ℝ 1 fun x : State => (m - x 2) * x 0
    fun_prop
  · exact contDiff_apply ℝ _ 3
  · change ContDiff ℝ 1 fun x : State => q ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
    fun_prop

theorem axial_flow_parts (d : HasDerivAt u (axialSheetFlow m q (u s)) s) :
    HasDerivAt (fun y => u y 0) ((m + u s 2) * u s 1) s ∧
    HasDerivAt (fun y => u y 1) ((m - u s 2) * u s 0) s ∧
    HasDerivAt (fun y => u y 2) (u s 3) s ∧
    HasDerivAt (fun y => u y 3) (q ^ 2 * (u s 0 ^ 2 + u s 1 ^ 2)) s := by
  have h := hasDerivAt_pi.mp d
  exact ⟨h 0, h 1, h 2, h 3⟩

/-- The electric potential cancels exactly in the derivative of the density. -/
theorem axial_density_deriv (d : HasDerivAt u (axialSheetFlow m q (u s)) s) :
    HasDerivAt (fun y => u y 0 ^ 2 + u y 1 ^ 2) (4 * m * u s 0 * u s 1) s := by
  obtain ⟨a, b, _⟩ := axial_flow_parts d
  convert (a.fun_pow 2).fun_add (b.fun_pow 2) using 1
  ring

theorem axial_density_rate (hm : 0 ≤ m) (x y : ℝ) :
    |4 * m * x * y| ≤ 2 * m * (x ^ 2 + y ^ 2) := by
  rw [abs_le']
  constructor
  · nlinarith only [mul_nonneg hm (sq_nonneg (x - y))]
  nlinarith only [mul_nonneg hm (sq_nonneg (x + y))]

/-- A nonzero initial density stays strictly positive. -/
theorem axial_density_pos (hm : 0 ≤ m) (h : 0 < u 0 0 ^ 2 + u 0 1 ^ 2)
    (d : ∀ y, HasDerivAt u (axialSheetFlow m q (u y)) y) (z : ℝ) :
    0 < u z 0 ^ 2 + u z 1 ^ 2 := by
  let f (x : ℝ) := u (z + x) 0 ^ 2 + u (z + x) 1 ^ 2
  let g (x : ℝ) := 4 * m * u (z + x) 0 * u (z + x) 1
  have df (x) : HasDerivAt f (g x) x := by
    simpa only [Function.comp_def, mul_one] using!
      (axial_density_deriv (d (z + x))).comp x ((hasDerivAt_id' x).const_add z)
  have l := planar_exp_bound (abs_le.mp le_rfl : -z ∈ Icc (-abs (-z)) (abs (-z))) le_rfl
    (show 0 ≤ 2 * m by positivity) (show 0 ≤ f 0 by unfold f; positivity)
    (fun x _ => df x) (fun x _ => by
      have e := abs_le'.mp (axial_density_rate hm (u (z + x) 0) (u (z + x) 1))
      exact ⟨fun _ => e.1, fun _ => e.2⟩)
  simp only [f, add_neg_cancel, add_zero] at l
  exact pos_of_mul_pos_left (h.trans_le l) (exp_pos _).le

end Zitter.SelfField
