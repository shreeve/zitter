/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SheetRead
import Mathlib.Tactic.IntervalCases

/-!
# The sixth derivative is necessary in the scalar problem

An exact example separates the mass from the magnitude of the charge.
These are derivatives of the number density, not factorial-scaled
Taylor coefficients. Both profiles come from global solutions.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 6 → ℝ
variable {m q : ℝ}

/-- A one-parameter family with identical number densities through
order five at the center and independently variable sixth derivative. -/
theorem sheet_five (hm : 1 ≤ m) (hp : m * q ^ 2 = 4) :
    ∃ u : ℝ → State, u 0 = ![1, 1, m+1/2, m-1/2, 0, 0] ∧ ContDiff ℝ 2 u ∧
      (∀ y, HasDerivAt u (planarSystem m q (u y)) y) ∧
      (let N := sheetDensity u
       N 0 = 1 ∧ N 1 = 1 ∧ N 2 = 1 ∧ N 3 = 1 ∧ N 4 = -15 ∧ N 5 = -79 ∧
       N 6 = -255 + 4*q^4 ∧ sheetRead N = some (m,q^2)) := by
  have h : 0 < m := by linarith
  have hq : q ≠ 0 := by intro e; rw [e] at hp; norm_num at hp
  obtain ⟨v,e,hv,sys⟩ := planar_global (z := ![1, 1, m+1/2, m-1/2, 0, 0]) h.le q
    (show 0 < m+1/2 by linarith) (show 0 < m-1/2 by linarith) rfl rfl
  refine ⟨v,e,hv,sys,?_⟩
  obtain ⟨z,a,b,c,f,g,j⟩ := sheet_derivatives e sys
  have d : m + 1/2 - (m-1/2) = 1 := by ring
  have w : m + 1/2 + (m-1/2) - 2*m = 0 := by ring
  have t : 4*(m^2-(m+1/2)*(m-1/2)) = 1 := by ring
  simp only [d,w,t] at a b c f g j
  norm_num at z a b c f g j
  have a₃ : sheetDensity v 3 = 1 := by linarith only [a,c]
  have a₄ : sheetDensity v 4 = -15 := by nlinarith only [b,f,hp]
  have a₅ : sheetDensity v 5 = -79 := by nlinarith only [a₃,g,hp]
  have a₆ : sheetDensity v 6 = -255 + 4*q^4 := by nlinarith only [a₄,j,hp]
  exact ⟨z,a,b,a₃,a₄,a₅,a₆,sheet_read_correct h hq one_ne_zero e sys
    (Or.inl (a.trans_ne one_ne_zero))⟩

/-- A factor of four in the mass is invisible through fifth order.
At sixth order the two density derivatives differ by exactly sixty. -/
theorem sheet_sixth_sharp :
    ∃ u v : ℝ → State, ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
      (∀ y, HasDerivAt u (planarSystem 1 2 (u y)) y) ∧
      (∀ y, HasDerivAt v (planarSystem 4 1 (v y)) y) ∧
      (∀ n ≤ 5, sheetDensity u n = sheetDensity v n) ∧
      sheetDensity u 6 = -191 ∧ sheetDensity v 6 = -251 ∧
      sheetRead (sheetDensity u) = some (1,4) ∧ sheetRead (sheetDensity v) = some (4,1) := by
  obtain ⟨u,_,hu,du,a,b,c,d,e,f,g,h⟩ := sheet_five (m := 1) (q := 2) le_rfl (by norm_num)
  obtain ⟨v,_,hv,dv,i,j,k,l,p,r,s,t⟩ :=
    sheet_five (m := 4) (q := 1) (by norm_num) (by norm_num)
  refine ⟨u,v,hu,hv,du,dv,?_,by norm_num [g],by norm_num [s],
    by norm_num at h; exact h,by simpa using t⟩
  intro n hn
  interval_cases n <;> simp [a,b,c,d,e,f,i,j,k,l,p,r]

/-- A zero profile gives no readout. -/
theorem sheet_zero :
    sheetDensity 0 = 0 ∧ sheetRead (sheetDensity 0) = none := by
  have e : sheetDensity 0 = 0 := by
    funext n
    simp [sheetDensity]
  rw [e]
  simp [sheetRead]

end Zitter.SelfField
