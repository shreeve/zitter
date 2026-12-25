/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySpinBind

/-!
# The complete order in each screened Coulomb multiplet
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem no_spin_tie (v : Ion z V Z) (hk : 1 ≤ k)
    (f : Mode k n e V F) (g : Mode (-(k + 1)) n e V G) : False := by
  obtain ⟨r,_,hr,p⟩ := v.outside 0
  exact spin_separate v.toElectric ⟨r,hr,p⟩ hk f g

/-- The higher j state in a fixed orbital channel lies strictly higher
at every excitation. Includes flat portions and jumps in the field. -/
theorem spin_order (v : Ion z V Z) (hk : 1 ≤ k) (n : ℕ) :
    energyAt k V n < energyAt (-(k + 1)) V n := by
  obtain ⟨F,f⟩ := v.mode (.inr hk) n
  obtain ⟨G,g⟩ := v.mode (k := -(k + 1)) (.inl (by linarith only [hk])) n
  exact (spin_le v.toElectric hk f g).lt_of_ne (fun i => no_spin_tie v hk f (i.symm ▸ g))

/-- The first step raises the orbital angular momentum by one.
The second raises total angular momentum at fixed orbital momentum.
Chaining at fixed principal label orders the entire multiplet. -/
theorem screened_chain (h : μ {0} = 0) (p : 0 < μ.real univ) (l : μ.real univ < z)
    (u : z < 1) (hk : 1 ≤ k) (n : ℕ) :
    energyAt (-k) (shield z μ) (n + 1) < energyAt k (shield z μ) n ∧
    energyAt k (shield z μ) n < energyAt (-(k + 1)) (shield z μ) n :=
  ⟨screen_order h p l u hk n,spin_order (cloud_field h l u) hk n⟩

end Zitter.BoundElectron.Parity
