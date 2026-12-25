/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundNormalized
import Zitter.AxialMoment

/-!
# Cartesian derivatives of the j = 1/2 electron doublet
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle

abbrev Position := EuclideanSpace ℝ (Fin 3)
abbrev Column := Fin 4 → ℂ

/-- The spatial Clifford action in the representation already checked in FreeDirac. -/
def slash (x : Position) (u : Column) : Column :=
  ∑ i : Fin 3, x i • (A i).mulVec u

theorem slash_square (x : Position) (u : Column) : slash x (slash x u) = ‖x‖ ^ 2 • u := by
  have h := congrArg (fun M : SpinMatrix 4 => M.mulVec u)
    (standard_relativistic 0 (fun i => x i))
  simpa [slash, A, freeHamiltonian, Matrix.sum_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, EuclideanSpace.real_norm_sq_eq] using h

theorem slash_lower (x : Position) {u : Column}
    (h : CorrelationCircle.B.mulVec u = u) :
    CorrelationCircle.B.mulVec (slash x u) = -slash x u := by
  have e (i : Fin 3) : CorrelationCircle.B * A i = -(A i * CorrelationCircle.B) :=
    standard_relations.anti _ _ (Fin.succ_ne_zero i).symm
  have w (i : Fin 3) :
      CorrelationCircle.B.mulVec ((A i).mulVec u) = -(A i).mulVec u := by
    rw [Matrix.mulVec_mulVec, e, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h]
  simp only [slash, Matrix.mulVec_sum, Matrix.mulVec_smul, w, smul_neg, Finset.sum_neg_distrib]

def axis (i : Fin 3) : Position := EuclideanSpace.single i 1

theorem axis_coord (i j : Fin 3) : axis i j = if j = i then 1 else 0 := by
  simp [axis, EuclideanSpace.single]

theorem radius_deriv {x : Position} (hx : 0 < ‖x‖) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖x + t • axis i‖) (x i / ‖x‖) 0 := by
  have d := (((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x).norm_sq
  have n : ‖x + (0 : ℝ) • axis i‖ ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hx.ne'
  have t := d.sqrt n
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero, one_smul, axis,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at t
  exact t.congr_deriv (by field_simp)

theorem slash_line (x : Position) (u : Column) (i : Fin 3) (t : ℝ) :
    slash (x + t • axis i) u = slash x u + t • (A i).mulVec u := by
  simp [slash, PiLp.add_apply, PiLp.smul_apply, axis_coord, add_smul, Finset.sum_add_distrib,
    ite_smul, mul_ite]

/-- Unscaled upper radial wave and coefficient of the spatial Clifford action. -/
def largeWave (P : ℝ → ℝ) (r : ℝ) := P r / r
def lowerWave (Q : ℝ → ℝ) (r : ℝ) := Q r / r ^ 2

/-- Even angular parity, either spin. The lower block has sign -i sigma·x in this
repository's convention for the raised spatial indices. -/
def spinor (P Q : ℝ → ℝ) (u : Column) (x : Position) : Column :=
  largeWave P ‖x‖ • u + Complex.I • (lowerWave Q ‖x‖ • slash x u)

/-- Cartesian gradient with radial derivatives f and h. -/
def gradient (x : Position) (u : Column) (f h w : ℝ) (i : Fin 3) : Column :=
  (f * (x i / ‖x‖)) • u +
    Complex.I • ((h * (x i / ‖x‖)) • slash x u + w • (A i).mulVec u)

theorem spinor_deriv {P Q : ℝ → ℝ} (u : Column) {x : Position} (hx : 0 < ‖x‖)
    {f h : ℝ} (hp : HasDerivAt (largeWave P) f ‖x‖)
    (hq : HasDerivAt (lowerWave Q) h ‖x‖) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => spinor P Q u (x + t • axis i))
      (gradient x u f h (lowerWave Q ‖x‖) i) 0 := by
  have r : ‖x‖ = ‖x + (0 : ℝ) • axis i‖ := by rw [zero_smul, add_zero]
  have p := hp.comp_of_eq 0 (radius_deriv hx i) r
  have q := hq.comp_of_eq 0 (radius_deriv hx i) r
  have s : HasDerivAt (fun t : ℝ => slash (x + t • axis i) u) ((A i).mulVec u) 0 := by
    simp_rw [slash_line]
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((A i).mulVec u)).const_add (slash x u)
  have d := (p.smul_const u).fun_add ((q.fun_smul s).fun_const_smul Complex.I)
  simp only [Function.comp_def, zero_smul, add_zero] at d
  rw [gradient, add_comm ((h * (x i / ‖x‖)) • slash x u)]
  exact d

theorem sum_gradient (x : Position) (u : Column) (f h w : ℝ) :
    (∑ i : Fin 3, (A i).mulVec (gradient x u f h w i)) =
      (f / ‖x‖) • slash x u +
        Complex.I • ((h / ‖x‖) • (‖x‖ ^ 2 • u) + (3 : ℝ) • (w • u)) := by
  have diag (i : Fin 3) : (A i).mulVec ((A i).mulVec u) = u := by
    rw [Matrix.mulVec_mulVec, A, standard_relations.square, Matrix.one_mulVec]
  have e (y z : ℝ) : y * (z / ‖x‖) = (y / ‖x‖) * z := by ring
  simp only [gradient, Matrix.mulVec_add, Matrix.mulVec_smul, diag, Finset.sum_add_distrib,
    e, mul_smul, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← slash, ← slash, slash_square]
  norm_cast
  rw [smul_comm w (3 : ℕ)]

end Zitter.BoundElectron
