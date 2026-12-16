/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarDerivatives

/-!
# Recovering mass and charge from a scalar density profile

The observation is the number density alone as a function of
the calibrated transverse coordinate. The input must come from a
resting sheet with zero field at its center. No initial values of
the potentials, mass or charge enter the formula.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 6 → ℝ
variable {m q r h k : ℝ} {u : ℝ → State}

/-- Density-only reading in the stationary planar model. Assumes
a positive mass and nonzero charge. The inputs are ordinary
derivatives of the number density at the center. The tests exclude
unsupported branches and zero denominators. They are not a check
that arbitrary input data solve the equations. -/
def sheetRead (N : ℕ → ℝ) : Option (ℝ × ℝ) :=
  let y := fun i => N i / N 0
  let d := y 1
  if N 0 ≤ 0 ∨ (d = 0 ∧ y 2 ≠ 0) then none else
  let B := if d = 0 then 0 else y 3 / d
  let W := 2 * y 2 - d^2 - B
  let R := y 4 - B * y 2
  if W = 0 then
    let P := -R / 4
    let Q := √((y 6 - B * y 4 + 60 * d^2 * P) / 4)
    if 0 < Q then some (P/Q, Q/N 0) else none
  else
    let m := |d^2 - y 2| / (2 * √W)
    let P := (2 * R - (y 5 - B * y 3) / d) / 12
    if 0 < W ∧ 0 < m then some (m, P / (m * N 0)) else none

private theorem normal_derivatives (hr : r ≠ 0) (e : u 0 = ![r, r, h, k, 0, 0])
    (sys : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    let y := fun i => sheetDensity u i / sheetDensity u 0
    let d := h-k
    let v := h+k-2*m
    let B := 4*(m^2-h*k)
    let Q := q^2*r^2
    y 1 = d ∧ y 2 = d^2 - 2*m*v ∧ y 3 = B*d ∧
    y 4 - B * y 2 = 2*Q*(v-2*m) ∧ y 5 - B * y 3 = 4*d*Q*(v-5*m) ∧
    (v = 0 → y 6 - B * y 4 = 4*Q^2 - 60*d^2*m*Q) := by
  obtain ⟨z,a,b,c,f,g,j⟩ := sheet_derivatives e sys
  intro y d v B Q
  have norm (i) : y i = sheetDensity u i / r^2 := by simp only [y,z]
  have diff (i j) : y i - B * y j = (sheetDensity u i - B * sheetDensity u j) / r^2 := by
    rw [norm i,norm j]
    ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [norm,a,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr)]
  · rw [norm,b,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr)]
  · rw [norm,c,a]
    unfold B d
    field_simp
  · rw [diff]
    unfold B
    rw [f]
    unfold Q v
    field_simp
  · rw [diff]
    unfold B
    rw [g]
    unfold Q d v
    field_simp
  · intro hz
    rw [diff]
    unfold B
    rw [j]
    change 2*r^2*Q*(-30*d^2*m+7*d^2*v+40*m^2*v-4*m*v^2+2*Q-10*v^3) / r^2 = _
    rw [hz]
    field_simp
    ring

/-- Read the positive mass and charge squared. If the density
slope is nonzero, the test always works. When the slope vanishes,
it also works if the second derivative vanishes. -/
theorem sheet_read_correct (hm : 0 < m) (hq : q ≠ 0) (hr : r ≠ 0)
    (e : u 0 = ![r, r, h, k, 0, 0]) (sys : ∀ y, HasDerivAt u (planarSystem m q (u y)) y)
    (obs : sheetDensity u 1 ≠ 0 ∨ sheetDensity u 2 = 0) :
    sheetRead (sheetDensity u) = some (m,q^2) := by
  let N := sheetDensity u
  let y := fun i => N i / N 0
  let d := h-k
  let v := h+k-2*m
  let B := 4*(m^2-h*k)
  let Q := q^2*r^2
  have z : N 0 = r^2 := (sheet_derivatives e sys).1
  have pos : 0 < N 0 := z.symm ▸ sq_pos_of_ne_zero hr
  have pq : 0 < Q := mul_pos (sq_pos_of_ne_zero hq) (sq_pos_of_ne_zero hr)
  obtain ⟨a,b,c,f,g,l⟩ := normal_derivatives hr e sys
  change y 1 = d at a
  change y 2 = d^2 - 2*m*v at b
  change y 3 = B*d at c
  change y 4 - B*y 2 = 2*Q*(v-2*m) at f
  change y 5 - B*y 3 = 4*d*Q*(v-5*m) at g
  have hd (p : d = 0) : y 2 = 0 := by
    rcases obs with t | t
    · exact ((div_ne_zero t pos.ne') (a.trans p)).elim
    · exact div_eq_zero_iff.mpr (Or.inl t)
  have hv (p : d = 0) : v = 0 := by
    have t := hd p
    rw [b,p] at t
    exact (mul_eq_zero.mp (show 2*m*v = 0 by linarith)).resolve_left (by positivity)
  have guard : ¬(N 0 ≤ 0 ∨ (d = 0 ∧ y 2 ≠ 0)) :=
    not_or.mpr ⟨pos.not_ge,fun a => a.2 (hd a.1)⟩
  have coeff : (if d = 0 then 0 else y 3 / d) = B := by
    split_ifs with t
    · have j : B = d^2 - 4*m*v - v^2 := by unfold B d v; ring
      rw [j,hv t,t]
      ring
    rw [c,mul_div_cancel_right₀ _ t]
  have W : 2 * y 2 - d^2 - B = v^2 := by
    rw [b]
    unfold d B v
    ring
  change sheetRead N = _
  unfold sheetRead
  dsimp only
  have yy (i) : N i / N 0 = y i := rfl
  simp only [yy, a, ite_eq_right guard, coeff, W]
  by_cases t : v = 0
  · have P : -(y 4 - B*y 2) / 4 = m*Q := by rw [f,t]; ring
    have l' : y 6 - B*y 4 = 4*Q^2 - 60*d^2*m*Q := l t
    have E : √((y 6 - B*y 4 + 60*d^2*(m*Q)) / 4) = Q := by
      rw [l',show (4*Q^2-60*d^2*m*Q+60*d^2*(m*Q))/4 = Q^2 by ring,sqrt_sq pq.le]
    rw [ite_eq_left (show v^2 = 0 by rw [t]; norm_num),P,E,ite_eq_left pq,
      mul_div_cancel_right₀ _ pq.ne',z]
    unfold Q
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hr)]
  · have nd : d ≠ 0 := mt hv t
    have mx : |d^2 - y 2| / (2 * √(v^2)) = m := by
      rw [b, sub_sub_cancel, sqrt_sq_eq_abs, abs_mul,abs_of_pos (by positivity : 0 < 2*m)]
      field_simp
    have P : (2 * (y 4 - B*y 2) - (y 5 - B*y 3) / d) / 12 = m*Q := by
      rw [f,g]
      field_simp
      ring
    rw [ite_eq_right (pow_ne_zero 2 t),mx,P,ite_eq_left (And.intro (sq_pos_of_ne_zero t) hm)]
    rw [z]
    unfold Q
    field_simp

/-- Three derivatives already give the mass whenever the displayed
denominators are nonzero. No charge or density normalization is
needed. Multiplying the whole profile by a positive constant makes
no change. -/
theorem sheet_third (hm : 0 < m) (hr : r ≠ 0) (e : u 0 = ![r, r, h, k, 0, 0])
    (sys : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    let N := sheetDensity u
    let d := N 1 / N 0
    let b := N 2 / N 0
    let W := 2*b - d^2 - N 3 / N 1
    N 1 ≠ 0 → W ≠ 0 → |d^2-b| / (2*√W) = m := by
  intro N d b W hn hw
  obtain ⟨_,_,_,j,_⟩ := sheet_derivatives e sys
  obtain ⟨i,l,_⟩ := normal_derivatives hr e sys
  have t : N 3 / N 1 = 4*(m^2-h*k) := by
    rw [show N 3 = 4*(m^2-h*k)*N 1 from j,mul_div_cancel_right₀ _ hn]
  let v := h+k-2*m
  change d = h-k at i
  change b = (h-k)^2 - 2*m*v at l
  have a : W = v^2 := by
    unfold W
    rw [t,i,l]
    unfold v
    ring
  have nv : v ≠ 0 := fun hv => hw (by rw [a,hv]; norm_num)
  rw [a,i,l,sub_sub_cancel,sqrt_sq_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*m)]
  field_simp

end Zitter.SelfField
