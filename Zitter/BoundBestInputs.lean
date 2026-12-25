/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundBestBracket

/-!
# Two nonempty minimax problems at the nominal hydrogen data
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Numerical witness. These are unconditional existence results at
the chosen central numbers. The tight *arithmetic* brackets do not
represent experimental uncertainties. -/
theorem hydrogen_best_values :
    let M : ℝ := 8.1871057880 / 6.62607015 * 10 ^ 14
    let x : ℝ := 1836.152673426
    let B : ℝ := (109678.7717 - 82258.9191) * 29979.2458
    let δ : ℝ := 10969.13
    ∀ m L U : ℝ, (m = M ∧ L = 15.699427 ∧ U = 15.699428) ∨
      (m = M * x / (x+1) ∧ L = 12.720951 ∧ U = 12.720952) →
    ∃ z ∈ Ioo (0 : ℝ) 1, ∃ r ∈ Ioo L U,
      bindingError (singleShell z 0) m B δ = r ∧
      ∀ μ : Measure ℝ≥0, ∀ [IsFiniteMeasure μ], 0 < μ.real univ → μ.real univ < 1 →
        r ≤ bindingError μ m B δ ∧ (bindingError μ m B δ = r ↔ μ = singleShell z 0) := by
  intro M x B δ m L U h
  have hm : 123491000000000 ≤ m := by
    rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> norm_num [M,x]
  obtain ⟨z,⟨p,q⟩,r,_,_,a,b,w⟩ := hydrogen_minimax (B := B) (δ := δ)
    hm (by norm_num [B]) (by norm_num [δ]) (by norm_num [B,δ])
  have t := single_total p.le 0
  have j := w (singleShell z 0) (by rwa [t]) (by rwa [t])
  refine ⟨z,⟨p,q⟩,r,?_,j.2.mpr rfl,w⟩
  refine p_balance_bracket p q (by linarith only [hm]) a b ?_ ?_ ?_ ?_ ?_ <;>
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num [M,x,B,δ]

end Zitter.BoundElectron
