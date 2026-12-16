/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.EuclideanVertex
import Zitter.VectorLimit

/-!
# Removing the four-ball cutoff

The estimates are independent of the external spin basis. They allow
the vertex transfer, the vector mass regulator and the Euclidean
ultraviolet cutoff to vary together, without ordering these limits.
-/

noncomputable section
namespace Zitter.Vertex
open Real Set Filter Topology VectorMoment

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m α : ℝ} {p k : Spacetime}

/-- At fixed spacelike momentum the limit of the raw four-ball diagrams
is the angularly reduced integral. -/
theorem cutoff_removed (h : Relativistic C m) (hm : 0 < m) (hp : Q p = m ^ 2)
    (hk : Q k = m ^ 2) (hn : 0 < n) (ht : Q (k - p) < 0)
    {e2 w : ℝ} (he : 0 ≤ e2) (hw : 0 ≤ w) :
    Tendsto (fun R => cutoffVertex R (gammaOf C) m e2 w p k) atTop
      (𝓝 (vertexIntegral (gammaOf C) m e2 w p k)) := by
  let a := vertexIntegral (gammaOf C) m e2 w p k
  have b := (retained_limit (A := fun R : ℝ => R) tendsto_id
    (tendsto_const_nhds (x := m^2-Q (k-p)+w))).mul_const a
  rw [one_mul] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (cutoff_band h hm hp hk hn ht hR he hw).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (cutoff_band h hm hp hk hn ht hR he hw).2

/-- Raw four-dimensional integral in a simultaneous limit. R is the UV
radius and W is the squared vector-to-fermion mass ratio. -/
theorem joint_limit {ι : Type*} {l : Filter ι} {P K : ι → Spacetime} {W A : ι → ℝ} {s : ℝ}
    (hn : 0 < n) (hm : 0 < m) (modes : OnShellModes C m) (hα : 0 ≤ α)
    (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0))
    (hs : 0 ≤ s) (pos : ∀ᶠ i in l, 0 ≤ W i) (mass : Tendsto W l (𝓝 s))
    (uv : Tendsto A l atTop) :
    Tendsto (fun i => cutoffVertex (A i) (gammaOf C) m (4*π*α) (W i*m^2) (P i) (K i)) l
      (𝓝 (α/(2*π)*moment s)) := by
  have t := vector_limit hn hm modes legs soft hs pos mass α
  have d := (soft.const_sub (m^2)).add (mass.mul_const (m^2))
  have b := (retained_limit uv d).mul t
  rw [one_mul] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b t ?_ ?_
  all_goals
    filter_upwards [legs,pos,uv.eventually (eventually_ge_atTop 0)] with i hi hw hR
    have band := cutoff_band ((onShellModes_iff hm.ne').mp modes) hm hi.1 hi.2.1 hn hi.2.2 hR
      (show 0 ≤ 4*π*α by positivity) (mul_nonneg hw (sq_nonneg m))
  · exact band.1
  · exact band.2

/-- Concrete Schwinger limit. Neither cutoff path needs to be monotone.
The zero Pauli term is excluded at positive α by uniqueness of the limit. -/
theorem schwinger_four_ball (hm : 0 < m) (hα : 0 ≤ α)
    {W A : ℝ → ℝ} (pos : ∀ᶠ b in 𝓝[>] 0, 0 ≤ W b) (mass : Tendsto W (𝓝[>] 0) (𝓝 0))
    (uv : Tendsto A (𝓝[>] 0) atTop) (a : ℝ) :
    Tendsto (fun b => cutoffVertex (A b) γhatUp m (4*π*α) (W b*m^2)
      (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 a) ↔ a = α/(2*π) := by
  have h : Tendsto (fun b => cutoffVertex (A b) γhatUp m (4*π*α) (W b*m^2)
      (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 (α/(2*π))) := by
    rw [← gammaOf_standard, ← mul_one (α/(2*π)), ← moment_zero]
    apply joint_limit (P := fun b => breit m (-b)) (K := breit m) (by decide) hm
      ((onShellModes_iff hm.ne').mpr (standard_relativistic m)) hα _ _ le_rfl pos mass uv
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have p : 0 < b := hb
      refine ⟨breit_shell m (-b), breit_shell m b, ?_⟩
      rw [breit_transfer]
      exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos p)
    · simp only [breit_transfer]
      have t : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0 : ℝ)))
      simpa using (t.pow 2).const_mul (-4 : ℝ)
  exact ⟨fun t => tendsto_nhds_unique t h, fun e => e.symm ▸ h⟩

/-- Explicit nontrivial path. The photon mass squared is b² and the
cutoff radius m²/b at transfer -4b². -/
theorem schwinger_path (hm : 0 < m) (hα : 0 ≤ α) (a : ℝ) :
    Tendsto (fun b => cutoffVertex (m^2/b) γhatUp m (4*π*α) (b^2)
      (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 a) ↔ a = α/(2*π) := by
  have t : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0 : ℝ)))
  have u : Tendsto (fun b : ℝ => m^2/b) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (sq_pos_of_pos hm)
  have w : Tendsto (fun b => b^2/m^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (t.pow 2).div_const (m^2)
  simpa only [div_mul_cancel₀ _ (sq_pos_of_pos hm).ne'] using
    schwinger_four_ball hm hα (Eventually.of_forall (fun _ => by positivity)) w u a

end Zitter.Vertex
