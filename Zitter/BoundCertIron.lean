/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertVerify

/-!
# An explicit charge window for hydrogen-like iron
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}

namespace Cert


/-- An interval for z, independently specified. It is not a
hypothesis about any energy or critical screening length. -/
def Iron (z : ℝ) : Prop := 0.189731166 ≤ z ∧ z ≤ 0.189731170

theorem iron_example : Iron (26 / 137.035999177) := by norm_num [Iron]

theorem Iron.box (h : Iron z) : 1 / 10 ≤ z ∧ z < 1 :=
  ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem Iron.square (h : Iron z) :
    359979150 ≤ 10000000000 * z ^ 2 ∧ 10000000000 * z ^ 2 ≤ 359979170 := by
  have p : 0 ≤ z := by linarith only [h.1]
  exact ⟨by linarith only [pow_le_pow_left₀ (by norm_num) h.1 2],
    by linarith only [pow_le_pow_left₀ p h.2 2]⟩

end Cert

end Zitter.BoundElectron.Parity
