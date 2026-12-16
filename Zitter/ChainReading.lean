/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainCausal
import Zitter.BreitAxis

/-!
# A spin measurement of every finite lepton chain

Each term starts with the same charge and one spin difference in the
Breit frame. The zero-insertion case includes the soft photon regulator.
For one or more insertions only the tensor data, analytic continuation
and the real-energy vertex enter the definition, with all outer limits
required to exist.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


open Vertex Dressed Breit

variable (S : Species) {m α b V ε : ℝ} {n : ℕ} {A : ℝ → ℝ}
  {P : ℂ → ℂ}

/-- Equality of the regulated spin-axis measurement with the Pauli
projection. The signed spectrum is constructed from the tensor data. -/
theorem axis_chain (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hε : 0 < ε) (hV : 0 ≤ V)
    (g : Continues (euclidean S γhatUp m α n) P) (a : Axis) :
    axisReading a P m b V α ε = diagram P V γhatUp m α ε (breit m (-b)) (breit m b) := by
  have h := line_continues S (standard_relativistic m) hm α hn
  rw [gammaOf_standard] at h
  have e := g.unique h
  have j (q : Causal.Space) (x : ℝ) :
      channel a P m b V ε q x = channel a (line S m α n) m b V ε q x := by
    have o := invariant_mem hε q x 0
    simp only [Complex.ofReal_zero, sub_zero] at o
    simp only [channel, e o, e (invariant_mem hε q x V)]
  have u := (axis_spectrum hm hb hε hV (weight_meas S α n) (mass_meas m)
    (sq_pos_of_pos hm) (mass_floor m) (inverse_moment S hm α n) a).2.2 α
  have l : axisReading a P m b V α ε = axisReading a (line S m α n) m b V α ε := by
    simp only [axisReading, j]
  rw [l]
  refine u.trans ?_
  rw [reading_eq hm hb, ← gammaOf_standard]
  rw [← gammaOf_standard] at g
  exact (diagram_congr S (standard_relativistic m) hm hn g hε _ _ _).symm

/-- Successive limits for exactly n contracted loops. At zero insertions
the photon mass b and its heavy translate follow the Schwinger path.
At positive orders the photon line must continue the actual contracted
Euclidean tensor, with each free line and charge subtraction specified. -/
def IsReading (m α : ℝ) (A : ℝ → ℝ) (a : Axis) : ℕ → ℝ → Prop
  | 0, v =>
    ∃ F : ℝ → ℝ, (∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto
      (axisReading a (fun z => 1 / (z - Complex.ofReal b ^ 2)) m b (m^4/b^2) α)
      (𝓝[>] 0) (𝓝 (F b))) ∧ Tendsto F (𝓝[>] 0) (𝓝 v)
  | n+1, v =>
    ∃ (P : ℂ → ℂ) (F : ℝ → ℝ), Continues (euclidean S γhatUp m α (n+1)) P ∧
      (∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (axisReading a P m b (A b*m^2) α)
        (𝓝[>] 0) (𝓝 (F b))) ∧ Tendsto F (𝓝[>] 0) (𝓝 v)

/-- All orders, masses in the species class, ultraviolet paths and both
transverse axes. No magnetic kernel or power rule occurs in IsReading. -/
theorem reading_iff (hm : 0 < m) (hα : 0 ≤ α) (uv : Tendsto A (𝓝[>] 0) atTop)
    (a : Axis) (n : ℕ) (v : ℝ) :
    IsReading S m α A a n v ↔ v = contribution S α n := by
  cases n with
  | zero =>
    rw [bare]
    exact axis_schwinger hm hα a v
  | succ n =>
    have h (P : ℂ → ℂ) (g : Continues (euclidean S γhatUp m α (n+1)) P) :
        (∃ F : ℝ → ℝ, (∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (axisReading a P m b (A b*m^2) α)
          (𝓝[>] 0) (𝓝 (F b))) ∧ Tendsto F (𝓝[>] 0) (𝓝 v)) ↔
        v = contribution S α (n+1) := by
      rw [← diagram_iff S hm hα (Nat.succ_pos _) g uv]
      refine exists_congr fun F => and_congr_left fun _ => eventually_congr ?_
      filter_upwards [self_mem_nhdsWithin,uv.eventually (eventually_ge_atTop 0)] with b hb u
      apply tendsto_congr'
      filter_upwards [self_mem_nhdsWithin] with ε he
      exact axis_chain S hm (Nat.succ_pos _) hb he (mul_nonneg u (sq_nonneg m)) g a
    constructor
    · rintro ⟨P,F,g,l,w⟩
      exact (h P g).mp ⟨F,l,w⟩
    intro q
    have c := line_continues S (standard_relativistic m) hm α (Nat.succ_pos n)
    rw [gammaOf_standard] at c
    obtain ⟨F,l,w⟩ := (h _ c).mpr q
    exact ⟨_,F,c,l,w⟩

theorem reading_examples (hm : 0 < m) (hα : 0 < α) (uv : Tendsto A (𝓝[>] 0) atTop)
    (a : Axis) (n : ℕ) :
    IsReading S m α A a n (contribution S α n) ∧ ¬ IsReading S m α A a n 0 := by
  rw [reading_iff S hm hα.le uv, reading_iff S hm hα.le uv]
  exact ⟨rfl,(contribution_pos _ hα _).ne⟩

end Zitter.BubbleChain
