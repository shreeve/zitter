/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityCartesian

/-!
# The ordering in terms of stationary Cartesian states with counted nodes
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {l n : ℕ}

theorem Ion.negative (v : Ion z V Z) (h : StateAt l false n V e) :
    energyAt (-(l + 1)) V n = e :=
  (v.label _ _ _ _).mp h

theorem Ion.positive (v : Ion z V Z) (h : StateAt l true n V e) :
    energyAt (l + 1) V n = e := by
  simpa [signedMass] using (v.label _ _ _ _).mp h

theorem next_index (l : ℕ) : (1 : ℝ) ≤ (l + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- At fixed j the negative- and positive-parity-index energy lists
strictly alternate for any extended positive source. -/
theorem extended_states (p : 0 < μ.real univ) (u : μ.real univ < 1)
    (w : μ ≠ singleShell (μ.real univ) 0)
    (f : StateAt l false n (shells μ) a) (g : StateAt l true n (shells μ) b)
    (h : StateAt l false (n + 1) (shells μ) c) : a < b ∧ b < c := by
  have v := charge_field p u
  rw [← v.negative f,← v.positive g,← v.negative h]
  exact interlace p u w (next_index l) n

theorem point_states (p : 0 < z) (u : z < 1)
    (f : StateAt l false (n + 1) (point z) a) (g : StateAt l true n (point z) b)
    (h : StateAt (l + 1) false n (point z) c) : a = b ∧ b < c := by
  have v := point_field p u
  rw [← v.negative f,← v.positive g,← v.negative h,Nat.cast_add,Nat.cast_one]
  exact ⟨(point_order p u (next_index l) n).symm,spin_order v (next_index l) n⟩

/-- Any three consecutive members starting at an aligned spin state.
All wave conditions here use the Cartesian Hamiltonian. -/
theorem screened_states (i : μ {0} = 0) (p : 0 < μ.real univ) (j : μ.real univ < z)
    (u : z < 1) (f : StateAt l false (n + 1) (shield z μ) a)
    (g : StateAt l true n (shield z μ) b) (h : StateAt (l + 1) false n (shield z μ) c) :
    a < b ∧ b < c := by
  have v := cloud_field i j u
  rw [← v.negative f,← v.positive g,← v.negative h,Nat.cast_add,Nat.cast_one]
  exact screened_chain i p j u (next_index l) n

end Zitter.BoundElectron.Parity
