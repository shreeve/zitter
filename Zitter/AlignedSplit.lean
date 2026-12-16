/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AlignedColumn

/-!
# Longitudinal and transverse Dirac equations on an aligned patch

The matrix equation separates because the transverse terms switch
the spin eigenspace. A nonzero mass then rules out a fixed longitudinal
velocity eigenspace on any neighborhood of a nonzero value.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
private abbrev S₃ := axialMatrix 3
private abbrev A₁ := currentMatrix 1
private abbrev A₂ := currentMatrix 2
private abbrev A₃ := currentMatrix 3
variable {ψ : Spinor} {a : Pot} {q m s : ℝ} {x : Spacetime}
variable {u v : Col} {r : ℂ}

private theorem opposite_zero {T : M} (hr : r ≠ 0)
    (h₁ : T.mulVec u = r • u) (h₂ : T.mulVec v = -(r • v)) (he : u = v) : v = 0 := by
  rw [he, h₂] at h₁
  have h : r • v = 0 := by
    funext i
    exact CharZero.eq_neg_self_iff.mp (congrFun h₁.symm i)
  exact (smul_eq_zero.mp h).resolve_left hr

private theorem split_column (hs : s ≠ 0) {P : Fin 4 → Col}
    (hv : S₃.mulVec u = (s : ℂ) • u)
    (hp : ∀ i, S₃.mulVec (P i) = (s : ℂ) • P i)
    (he : ∑ i, (currentMatrix i).mulVec (P i) = m • β₀.mulVec u) :
    P 0 + A₃.mulVec (P 3) = m • β₀.mulVec u ∧
      P 1 = (-(Complex.I * s) : ℂ) • P 2 := by
  obtain ⟨_, _, _, _, b, _, _, _, _⟩ := aligned_matrices u
  obtain ⟨_, _, _, _, _, z, _, _, _⟩ := aligned_matrices (P 3)
  obtain ⟨_, _, _, _, _, _, x, _, _⟩ := aligned_matrices (P 1)
  obtain ⟨_, _, _, _, _, _, _, y, d⟩ := aligned_matrices (P 2)
  let L := m • β₀.mulVec u - P 0 - A₃.mulVec (P 3)
  let T := A₁.mulVec (P 1) + A₂.mulVec (P 2)
  have l : S₃.mulVec L = (s : ℂ) • L := by
    unfold L
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, b, z, hv, hp, hp,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    module
  have t : S₃.mulVec T = -((s : ℂ) • T) := by
    unfold T
    rw [Matrix.mulVec_add, x, y, hp, hp, Matrix.mulVec_smul, Matrix.mulVec_smul]
    module
  rw [Fin.sum_univ_four, show currentMatrix 0 = 1 from current_entries 0,
    Matrix.one_mulVec] at he
  have lt : L = T := by
    unfold L T A₁ A₂ A₃
    rw [← he]
    abel
  have h := opposite_zero (Complex.ofReal_ne_zero.mpr hs) l t lt
  constructor
  · have r := lt.trans h
    unfold L at r
    have h' := sub_eq_iff_eq_add.mp (sub_eq_zero.mp r)
    rw [h', add_comm]
  have j := congrArg A₁.mulVec h
  unfold T at j
  rw [Matrix.mulVec_add, d, hp, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, (aligned_matrices (P 1)).1, (aligned_matrices (P 2)).1,
    Matrix.mulVec_zero] at j
  rw [neg_smul, ← smul_smul]
  exact eq_neg_of_add_eq_zero_left j

/-- A fixed extreme sign on a neighborhood forces the transverse
combination to vanish and leaves the one-dimensional massive equation. -/
theorem aligned_split (eq : DiracMatrixA m 1 q a ψ) (hψ : Differentiable ℝ ψ)
    (hs : s = 1 ∨ s = -1)
    (h : ∀ᶠ y in 𝓝 x, axialCurrent (ψ y) 3 = s * waveCurrent (ψ y) 0) :
    kineticColumn q a ψ 0 x + A₃.mulVec (kineticColumn q a ψ 3 x) = m • β₀.mulVec (ψ x) ∧
    kineticColumn q a ψ 1 x = (-(Complex.I * s) : ℂ) • kineticColumn q a ψ 2 x := by
  have u := h.mono fun _ hy => axial_extreme hs hy
  exact split_column (P := fun i => kineticColumn q a ψ i x) (u := ψ x) (m := m)
    (s := s) (by rcases hs with rfl | rfl <;> norm_num) u.self_of_nhds
    (kinetic_eigen hψ u q a) (contracted_equation eq hψ x)

/-- Under alignment a longitudinal velocity eigenstate persisting on a
neighborhood must vanish there if the mass is nonzero. -/
theorem aligned_velocity (eq : DiracMatrixA m 1 q a ψ) (hψ : Differentiable ℝ ψ)
    (hm : m ≠ 0) (hs : s = 1 ∨ s = -1)
    (h : ∀ᶠ y in 𝓝 x, axialCurrent (ψ y) 3 = s * waveCurrent (ψ y) 0)
    (hr : r ≠ 0) (he : ∀ᶠ y in 𝓝 x, A₃.mulVec (ψ y) = r • ψ y) : ψ x = 0 := by
  have d := kinetic_eigen hψ he q a
  have k := (aligned_split eq hψ hs h).1
  have l : A₃.mulVec (kineticColumn q a ψ 0 x + A₃.mulVec (kineticColumn q a ψ 3 x)) =
      r • (kineticColumn q a ψ 0 x + A₃.mulVec (kineticColumn q a ψ 3 x)) := by
    rw [Matrix.mulVec_add, d, d, Matrix.mulVec_smul, smul_add, d]
  have b := (aligned_matrices (ψ x)).2.2.2.1
  have p : A₃.mulVec (m • β₀.mulVec (ψ x)) = -(r • m • β₀.mulVec (ψ x)) := by
    rw [Matrix.mulVec_smul, b, he.self_of_nhds, Matrix.mulVec_smul]
    module
  have z := (smul_eq_zero.mp (opposite_zero hr l p k)).resolve_left hm
  rw [← (aligned_matrices (ψ x)).2.2.1, z, Matrix.mulVec_zero]

end Zitter.SelfField
