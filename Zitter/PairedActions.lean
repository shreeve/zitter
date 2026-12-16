/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SectorPair

/-!
# Opposite charges in the two spatial equations

Project onto the upper pair before and after the antilinear flip.
The resulting magnetic operators act with opposite charges.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}
private abbrev plus := CorrelationCircle.P
private abbrev minus : M := 1 - CorrelationCircle.P

private theorem flip_add (u v : Col) :
    sectorFlip (u + v) = sectorFlip u + sectorFlip v := by
  funext i
  fin_cases i <;> simp [sectorFlip] <;> ring

private theorem flip_real (u : Col) (r : ℝ) : sectorFlip (r • u) = r • sectorFlip u := by
  funext i
  fin_cases i <;> simp [sectorFlip, Complex.real_smul]

private theorem flip_neg (u : Col) : sectorFlip (-u) = -sectorFlip u := by
  simpa using flip_real u (-1)

private theorem flip_beta (u : Col) : sectorFlip (β₀.mulVec u) = -β₀.mulVec (sectorFlip u) := by
  funext i
  fin_cases i <;> simp [sectorFlip, β₀, CorrelationCircle.B, standardCoeffs,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem flip_alpha (u : Col) (i : Fin 3) :
    sectorFlip ((currentMatrix i.succ).mulVec u) =
      -(currentMatrix i.succ).mulVec (sectorFlip u) := by
  rw [current_entries]
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [A, standardCoeffs, sectorFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem flip_deriv (hψ : ContDiff ℝ 2 ψ) (i : Fin 4) (x : Spacetime) :
    firstD (fun z => sectorFlip (ψ z)) i x = sectorFlip (firstD ψ i x) := by
  apply (first_line ((flip_smooth hψ).differentiable (by decide)) x i).unique
  have h := hasDerivAt_pi.mp (first_line (hψ.differentiable (by decide)) x i)
  rw [hasDerivAt_pi]
  intro j
  fin_cases j
  · exact (h 3).star
  · exact (h 2).star.neg
  · exact (h 1).star
  · exact (h 0).star.neg

private theorem flip_kinetic (hψ : ContDiff ℝ 2 ψ) (q : ℝ) (a : Pot) (i : Fin 4) (x : Spacetime) :
    sectorFlip (kineticColumn q a ψ i x) =
      -kineticColumn (-q) a (fun z => sectorFlip (ψ z)) i x := by
  rw [kineticColumn, kineticColumn, flip_deriv hψ, sub_eq_add_neg, flip_add, flip_neg,
    flip_real, sectorFlip_smul, Complex.star_def, Complex.conj_I]
  module

/-- The antilinear sector flip reverses the sign of the connection
in the spatial operator. -/
theorem flip_action (hψ : ContDiff ℝ 2 ψ) (q : ℝ) (a : Pot) (x : Spacetime) :
    spatialAction (-q) a (fun z => sectorFlip (ψ z)) x = sectorFlip (spatialAction q a ψ x) := by
  simp only [spatialAction, flip_neg, Fin.sum_univ_three, flip_add, flip_alpha,
    flip_kinetic hψ, Matrix.mulVec_neg, neg_neg]

/-- The sector flip preserves the pure mass time equation while
reversing the charge. This is independent of the spatial equation. -/
theorem flip_mass_rate (hψ : ContDiff ℝ 2 ψ)
    (e : kineticColumn q a ψ 0 x = m • β₀.mulVec (ψ x)) :
    kineticColumn (-q) a (fun z => sectorFlip (ψ z)) 0 x = m • β₀.mulVec (sectorFlip (ψ x)) := by
  have h := flip_kinetic hψ q a 0 x
  rw [e, flip_real, flip_beta, smul_neg, neg_inj] at h
  exact h.symm

private theorem alpha_plus (i : Fin 3) :
    currentMatrix i.succ * plus = minus * currentMatrix i.succ := by
  have h : currentMatrix i.succ = A i := by rw [current_entries]; fin_cases i <;> rfl
  have b : A i * β₀ = -(β₀ * A i) := standard_relations.anti _ _ (Fin.succ_ne_zero i)
  rw [h, show minus = 1 - plus by rfl, sub_mul, one_mul]
  unfold plus CorrelationCircle.P
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, b]
  module

theorem project_action (hψ : ContDiff ℝ 2 ψ) (q : ℝ) (a : Pot) (x : Spacetime) :
    spatialAction q a (fun z => plus.mulVec (ψ z)) x = minus.mulVec (spatialAction q a ψ x) := by
  have p (i : Fin 4) : kineticColumn q a (fun z => plus.mulVec (ψ z)) i x =
      plus.mulVec (kineticColumn q a ψ i x) := by
    rw [kineticColumn, kineticColumn, mulVec_first _ (hψ.of_le (by decide)),
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [spatialAction, spatialAction, Matrix.mulVec_neg, Matrix.mulVec_sum]
  simp_rw [p, Matrix.mulVec_mulVec, alpha_plus]

private theorem minus_beta : minus * β₀ = -minus := by
  rw [show minus = 1 - plus by rfl, sub_mul, one_mul]
  unfold plus CorrelationCircle.P
  rw [smul_mul_assoc, add_mul, one_mul, show β₀ * β₀ = 1 from standard_relations.square 0]
  unfold β₀
  module

private theorem cancel_actions (u : Col) (f : ℂ) (r : ℝ) :
    f • r • (-star f) • u + (r * Complex.normSq f) • u = 0 := by
  rw [smul_comm f r, smul_smul f, mul_neg, Complex.star_def, Complex.mul_conj,
    neg_smul, Complex.coe_smul]
  module

/-- The rate balance cancels the residual mass terms when the
upper wave is multiplied by the local ratio and added to the
flipped one. The orientation of the alternating tensor fixes the sign. -/
theorem paired_actions (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (p : kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x))
    (bal : c * scalarDensity (ψ x) = (m - d) * waveCurrent (ψ x) 0)
    (nz : upperWeight (ψ x) ≠ 0) {f : ℂ}
    (link : plus.mulVec (sectorFlip (ψ x)) = f • plus.mulVec (ψ x)) :
    f • spatialAction q a (fun z => plus.mulVec (ψ z)) x +
      spatialAction (-q) a (fun z => plus.mulVec (sectorFlip (ψ z))) x = 0 := by
  obtain ⟨r,v⟩ := sector_ratio nz link bal
  have h : spatialAction q a ψ x = c • ψ x + (d-m) • β₀.mulVec (ψ x) := by
    rw [spatialAction_time eq (hψ.differentiable (by decide)), p]
    module
  have hit : minus.mulVec (spatialAction q a ψ x) = (c+m-d) • minus.mulVec (ψ x) := by
    rw [h, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, minus_beta, Matrix.neg_mulVec]
    module
  have other : minus.mulVec (sectorFlip (spatialAction q a ψ x)) =
      (c+d-m) • minus.mulVec (sectorFlip (ψ x)) := by
    rw [h, flip_add, flip_real, flip_real, flip_beta, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_mulVec, minus_beta, Matrix.neg_mulVec]
    module
  rw [project_action hψ, project_action (flip_smooth hψ), flip_action hψ,
    hit, other, v, r, cancel_actions]

end Zitter.SelfField
