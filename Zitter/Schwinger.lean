/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VertexShape

/-!
# The Schwinger coefficient from the spacelike one-loop vertex

The input is the order-e² QED vertex rule in VertexRadial, with e² = 4πα.
A wave with a complete mass shell fixes the free Clifford algebra. Relativity
alone does not supply the interaction, loop measure, or fine-structure constant.
The limit uses no identification of the charge with an orbit.
-/

noncomputable section
namespace Zitter.Vertex

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}
open Real Set Filter Topology

/-- Every nonempty massive representation and every nontrivial approach along the
spacelike mass shell give the same unique static Pauli coefficient. -/
theorem schwinger_limit {ι : Type*} {l : Filter ι} [l.NeBot] {P K : ι → Spacetime}
    (hn : 0 < n) (hm : 0 < m) (modes : OnShellModes C m)
    (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0)) (α a : ℝ) :
    Tendsto (fun i => vertexIntegral (gammaOf C) m (4*π*α) 0 (P i) (K i)) l (𝓝 a) ↔
      a = α / (2*π) := by
  have rel := (onShellModes_iff hm.ne').mp modes
  have arg : Tendsto (fun i => -Q (K i - P i)/m^2) l (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using soft.neg.div_const (m^2), ?_⟩
    filter_upwards [legs] with i hi
    exact div_nonneg (neg_nonneg.mpr hi.2.2.le) (sq_nonneg m)
  have base := (shape_limit.comp arg).const_mul (α/(2*π))
  rw [mul_one] at base
  have res : Tendsto (fun i => vertexIntegral (gammaOf C) m (4*π*α) 0 (P i) (K i))
      l (𝓝 (α/(2*π))) := by
    refine base.congr' ?_
    filter_upwards [legs] with i hi
    exact (vertex_shape rel hm.ne' hi.1 hi.2.1 hn hi.2.2 α).symm
  exact ⟨fun h => tendsto_nhds_unique h res, fun e => e.symm ▸ res⟩

/-- Incoming and outgoing spatial momenta have opposite signs. The invariant
spacelike transfer is -4b² for b > 0. -/
def breit (m b : ℝ) : Spacetime := ![√(m^2 + b^2), b, 0, 0]

theorem breit_energy (hm : 0 < m) (b : ℝ) : 0 < (breit m b) 0 := by
  change 0 < √(m^2 + b^2)
  positivity

theorem breit_shell (m b : ℝ) : Q (breit m b) = m^2 := by
  simp [Q_apply, breit, sq_sqrt (show 0 ≤ m^2 + b^2 by positivity)]

theorem breit_transfer (m b : ℝ) :
    Q (breit m b - breit m (-b)) = -4*b^2 := by
  simp [Q_apply, breit]
  ring

/-- A concrete nonvacuous realization using precisely the project's
four Dirac-Pauli matrices, with b decreasing to zero through positive values. -/
theorem schwinger_iff (hm : 0 < m) (α a : ℝ) :
    Tendsto (fun b : ℝ => vertexIntegral γhatUp m (4*π*α) 0
      (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 a) ↔ a = α / (2*π) := by
  rw [← gammaOf_standard]
  apply schwinger_limit (P := fun b => breit m (-b)) (K := breit m) (by decide) hm
    ((onShellModes_iff hm.ne').mpr (standard_relativistic m))
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have pos : 0 < b := hb
    refine ⟨breit_shell m (-b), breit_shell m b, ?_⟩
    rw [breit_transfer]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos pos)
  · simp only [breit_transfer]
    have t : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0:ℝ)))
    simpa using (t.pow 2).const_mul (-4 : ℝ)

/-- For positive coupling the uncorrected Dirac value fails this test. -/
theorem schwinger_nonzero (hm : 0 < m) {α : ℝ} (hα : 0 < α) :
    ¬ Tendsto (fun b : ℝ => vertexIntegral γhatUp m (4*π*α) 0
      (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 0) := by
  rw [schwinger_iff hm]
  exact (show 0 < α / (2*π) by positivity).ne

end Zitter.Vertex
