/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngularJ

/-!
# Maximum-projection states in both spin-orbit branches
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

theorem winding_projection (l : ℕ) (x : Position) (u : Column) (D : Fin 3 → Column) :
    twiceJz x (winding l x • u)
      (fun i => windingJet l x i • u + winding l x • D i) =
      winding l x • twiceJz x u D + (2 * (l : ℂ)) • (winding l x • u) := by
  have h : sigmaZ (winding l x • u) = winding l x • sigmaZ u := by
    funext i
    fin_cases i <;> simp [sigmaZ]
  funext i
  rw [twiceJz,twiceJz,h]
  simp only [orbitalZ, Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Complex.real_smul]
  linear_combination 2 * u i * winding_axial l x

theorem winding_raise (l : ℕ) (x : Position) (u : Column) (D : Fin 3 → Column) :
    jRaise x (winding l x • u)
      (fun i => windingJet l x i • u + winding l x • D i) =
      winding l x • jRaise x u D := by
  have h : (![ (winding l x • u) 1,0,(winding l x • u) 3,0] : Column) =
      winding l x • (![u 1,0,u 3,0] : Column) := by
    funext i
    fin_cases i <;> simp
  funext i
  rw [jRaise,jRaise,h]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Complex.real_smul]
  linear_combination u i * raise_winding l x

/-- Both branches based on the same monomial have j = l + 1/2.
The physical spin-orbit pair compares l = k (negative index) with
l = k-1 (positive index). -/
theorem stretched_j (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) (p q : ℝ) (x : Position) :
    let u := stretched l flip P Q x
    let D := stretchedJet l flip P Q x p q
    twiceJz x u D = (2 * (l : ℂ) + 1) • u ∧ jRaise x u D = 0 := by
  dsimp only [stretched]
  unfold stretchedJet
  rw [winding_projection,winding_raise]
  unfold jet spinor
  rw [← column, base_projection, base_raise,add_smul,one_smul,smul_zero,add_comm]
  exact ⟨rfl,rfl⟩

theorem stretched_numbers {flip : Bool} (h : Eigen m E V (stretched l flip P Q))
    (hx : 0 < ‖x‖) :
    let u := stretched l flip P Q x
    let D := differential (stretched l flip P Q) x
    angularK x u D = -signedMass flip (l + 1) • u ∧
    twiceJz x u D = (2 * (l : ℂ) + 1) • u ∧ jRaise x u D = 0 := by
  obtain ⟨a,b⟩ := h.stretched_diff hx
  have y : differential (stretched l flip P Q) x =
      stretchedJet l flip P Q x (deriv P ‖x‖) (deriv Q ‖x‖) :=
    funext (fun i => (stretched_deriv l flip hx a.hasDerivAt b.hasDerivAt i).deriv)
  dsimp only
  rw [y]
  exact ⟨k_stretched l flip P Q _ _ hx,stretched_j l flip P Q _ _ x⟩

end Zitter.BoundElectron
