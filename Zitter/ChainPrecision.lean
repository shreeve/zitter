/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainValue

/-!
# One finite-precision sample for every spacelike and static reading

At each tolerance below threshold the tilted polynomial fixes the
optimal algorithms and their errors. The coefficient multiplying
the additional sample is derived from the outer kernel.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Recovery

variable {p q : ℝ[X]} {W : ℝ → ℝ} {x t : ℝ} {n : ℕ}

private theorem space_sign (h : ∀ y ≤ 0, 0 < p.eval y) (hx : 0 < x) :
    ∀ v ≥ 0, ∀ u, 0 ≤ spacelike p x v * u ↔ 0 ≤ p.eval v * u := by
  intro v hv u
  have b := h (-1/x) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  rw [spacelike,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ b,zero_mul,
    le_div_iff₀ (by positivity : 0 < v + 1/x),zero_mul]

variable (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (d : p.degree = n) (h : ∀ y ≤ 0, 0 < p.eval y)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0)
    (ht : t ∈ Ico (0 : ℝ) 1)
    (l : (q + X * p).natDegree ≤ n) (b : ∀ y ≤ 0, 0 < q.eval y)
    (u : ∀ r : ℝ[X], r.natDegree ≤ n →
      readout r.eval (Cut.dual q W) = t * readout r.eval (Cut.dual p W))

include i s nz d h z ht l b u in
/-- Exact worst-case error and an attaining estimator with the new
measurement. Strict improvement holds even after the magnetic integral. -/
theorem calibrated_static :
    let τ := t * threshold p W n
    let c := magneticGain q * p.leadingCoeff
    let R := radius (Static.kernel q) W + |c| * τ
    WithMoment (Static.kernel 1) W n τ (fun y a => readout (Static.kernel q) y + c*a) R ∧
      readout (Static.kernel 1) (Cut.dual q W) = R ∧
      IsLeast {r | ∃ A, WithMoment (Static.kernel 1) W n τ A r} R ∧
      R < radius (Static.kernel p) W := by
  obtain ⟨a,e,w⟩ := calibrated i s d z ht.1 u (gain_pos b).le
    (fun _ j => Static.magnetic_int b j) (static_sign b)
    (fun _ j y => ⟨(Static.plain j).1,add_sample_static j y d l b⟩)
  refine ⟨a,e,w,?_⟩
  have m := (Static.preserves h (natDegree_le_of_degree_le d.le) _
    (Cut.dual_int q i) (dual_support s q) (tilted_zeros z u)).2
  exact e.symm.trans_lt (m.symm.trans_lt (strict_reduction i nz d ht.2 u
    (fun _ j => Static.magnetic_int h j) (fun _ hv => Static.sign h hv)))

include i s nz d h z ht l b u in
/-- A new normalization, with precisely the same q and the same pair
of extremal signals, solves every spacelike problem. -/
theorem calibrated_point (hx : 0 < x) :
    let τ := t * threshold p W n
    let c := 1 / q.eval (-1/x) * p.leadingCoeff
    let R := radius (spacelike q x) W + |c| * τ
    WithMoment (spacelike 1 x) W n τ (fun y a => readout (spacelike q x) y + c*a) R ∧
      readout (spacelike 1 x) (Cut.dual q W) = R ∧
      IsLeast {r | ∃ A, WithMoment (spacelike 1 x) W n τ A r} R ∧
      R < radius (spacelike p x) W := by
  have pos := b (-1/x) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  obtain ⟨a,e,w⟩ := calibrated i s d z ht.1 u (one_div_pos.mpr pos).le
    (fun _ j => point_int q hx j) (point_sign b hx)
    (fun _ j y => ⟨point_int 1 hx j,add_sample_point j y d l b hx⟩)
  refine ⟨a,e,w,?_⟩
  have m := point_exact (natDegree_le_of_degree_le d.le) h hx (Cut.dual_int q i) (tilted_zeros z u)
  exact e.symm.trans_lt (m.symm.trans_lt (strict_reduction i nz d ht.2 u
    (fun _ j => point_int p hx j) (space_sign h hx)))

include i s nz d h z ht in
/-- Simultaneous existence of the nodes and certificate hypotheses
used in calibrated_point and calibrated_static. -/
theorem new_nodes :
    ∃ (q : ℝ[X]) (B : Finset ℝ), q.degree = ↑(n + 1) ∧
      B.card = n + 1 ∧ (∀ v ∈ B, v ∈ Ioo (0 : ℝ) (1/4) ∧ q.eval v = 0) ∧
      (q + X * p).natDegree ≤ n ∧ (∀ y ≤ 0, 0 < q.eval y) ∧
      ∀ r : ℝ[X], r.natDegree ≤ n →
        readout r.eval (Cut.dual q W) = t * readout r.eval (Cut.dual p W) := by
  obtain ⟨q,dq,m,e⟩ := tilted_polynomial i d ht
  obtain ⟨B,c,a⟩ := tilted_nodes i s nz ht dq e
  exact ⟨q,B,dq,c,a,m,tilted_exterior i nz d h z ht.1 m e,e⟩

end Recovery

end Zitter.BubbleChain
