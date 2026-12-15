/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-! # Minkowski coordinates shared by the matrix and spacetime-algebra developments -/

noncomputable section

namespace Zitter

/-- Minkowski signature weights `η = (1, −1, −1, −1)`. -/
def η : Fin 4 → ℝ := ![1, -1, -1, -1]

/-- Minkowski space `ℝ^{1,3}`; coordinate `0` is time. -/
abbrev Spacetime := Fin 4 → ℝ

/-- The Minkowski quadratic form `Q(x) = x₀² − x₁² − x₂² − x₃²`. -/
def Q : QuadraticForm ℝ Spacetime := QuadraticMap.weightedSumSquares ℝ η

theorem Q_apply (x : Spacetime) : Q x = x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 := by
  simp [Q, η, Fin.sum_univ_four]; ring

/-- The standard basis vector `e_μ` of `ℝ^{1,3}`. -/
def basis (μ : Fin 4) : Spacetime := Pi.single μ 1

end Zitter
