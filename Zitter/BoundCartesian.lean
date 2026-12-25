/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundGradient

/-!
# Equivalence with the Cartesian Dirac eigenvalue equation
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField

/-- The stationary minimally coupled Dirac equation off the source. Each Cartesian
derivative is witnessed, never filled in with a default value at a singularity. -/
def Eigen (m E : ℝ) (V : ℝ → ℝ) (ψ : Position → Column) : Prop :=
  ∀ x : Position, 0 < ‖x‖ → ∃ D : Fin 3 → Column,
    (∀ i : Fin 3, HasDerivAt (fun t : ℝ => ψ (x + t • axis i)) (D i) 0) ∧
    staticHamiltonian m 1 (V ‖x‖) 0 (ψ x) D = E • ψ x

variable {m E r : ℝ} {V P Q : ℝ → ℝ}

theorem large_deriv {p : ℝ} (hp : HasDerivAt P p r) (hr : 0 < r) :
    HasDerivAt (largeWave P) ((p - P r / r) / r) r := by
  refine (hp.fun_div (hasDerivAt_id' r) hr.ne').congr_deriv ?_
  field_simp

theorem lower_deriv {q : ℝ} (hq : HasDerivAt Q q r) (hr : 0 < r) :
    HasDerivAt (lowerWave Q) ((q - 2 * Q r / r) / r ^ 2) r := by
  refine (hq.fun_div ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ hr.ne')).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp

/-- Gradient of the full spinor with p = P' and q = Q'. -/
def jet (P Q : ℝ → ℝ) (u : Column) (x : Position) (p q : ℝ) : Fin 3 → Column :=
  gradient x u ((p - P ‖x‖ / ‖x‖) / ‖x‖)
    ((q - 2 * Q ‖x‖ / ‖x‖) / ‖x‖ ^ 2) (lowerWave Q ‖x‖)

theorem jet_deriv {x : Position} (hx : 0 < ‖x‖) (u : Column)
    {p q : ℝ} (hp : HasDerivAt P p ‖x‖) (hq : HasDerivAt Q q ‖x‖) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => spinor P Q u (x + t • axis i)) (jet P Q u x p q i) 0 :=
  spinor_deriv u hx (large_deriv hp hx) (lower_deriv hq hx) i

/-- Both ODE residuals come from the Cartesian Hamiltonian. The terms 2/r and
3 from differentiating the lower radial coefficient and the three coordinates
combine to give the lower equation's single 1/r term. -/
theorem residual (m E v : ℝ) (P Q : ℝ → ℝ) {x : Position} (hx : 0 < ‖x‖)
    {u : Column} (hu : CorrelationCircle.B.mulVec u = u) (p q : ℝ) :
    staticHamiltonian m 1 v 0 (spinor P Q u x) (jet P Q u x p q) - E • spinor P Q u x =
      ((q - ((E - m - v) * P ‖x‖ - Q ‖x‖ / ‖x‖)) / ‖x‖) • u -
        ((p - (P ‖x‖ / ‖x‖ - (m + E - v) * Q ‖x‖)) / ‖x‖ ^ 2) •
          (Complex.I • slash x u) := by
  rw [staticHamiltonian, jet, sum_gradient, spinor, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hu, slash_lower x hu, staticAction, one_smul]
  simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, smul_add,
    smul_smul (-Complex.I) Complex.I, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    neg_smul, smul_neg, largeWave, lowerWave]
  simp only [smul_comm Complex.I (_ : ℝ)]
  generalize Complex.I • slash x u = z
  match_scalars <;> field_simp <;> ring

theorem Radial.eigen (h : Radial m E V P Q) {u : Column}
    (hu : CorrelationCircle.B.mulVec u = u) : Eigen m E V (spinor P Q u) := by
  intro x hx
  refine ⟨_, jet_deriv hx u (h.upper _ hx) (h.lower _ hx), ?_⟩
  apply sub_eq_zero.mp
  rw [residual m E (V ‖x‖) P Q hx hu]
  simp

theorem upper_up : CorrelationCircle.B.mulVec spinUp = spinUp := by
  funext i
  fin_cases i <;> simp [CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, spinUp]

def spinDn : Column := ![0, 1, 0, 0]

theorem upper_down : CorrelationCircle.B.mulVec spinDn = spinDn := by
  funext i
  fin_cases i <;> simp [CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, spinDn]

theorem ray_norm (hr : 0 < r) : ‖r • axis 2‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h : ‖axis 2‖ = 1 := by
    have e : ‖axis 2‖ ^ 2 = 1 := by
      simp [EuclideanSpace.real_norm_sq_eq, axis_coord]
    nlinarith [norm_nonneg (axis 2)]
  rw [h, mul_one]

theorem ray_slash (r : ℝ) : slash (r • axis 2) spinUp = ![0, 0, -(r : ℂ), 0] := by
  funext i
  fin_cases i <;> simp [slash, axis_coord, A, standardCoeffs, Fin.sum_univ_three, spinUp]

theorem ray_amplitudes (P Q : ℝ → ℝ) (hr : 0 < r) :
    P r = r * (spinor P Q spinUp (r • axis 2) 0).re ∧
    Q r = -r * (spinor P Q spinUp (r • axis 2) 2).im := by
  rw [spinor, ray_norm hr, ray_slash]
  simp [largeWave, lowerWave, spinUp, -Complex.ofReal_div]
  constructor <;> field_simp

/-- Along the positive z axis the upper and lower entries recover P and Q.
Thus their regularity need not be added to the reverse implication. -/
theorem Eigen.radial_diff (h : Eigen m E V (spinor P Q spinUp)) (hr : 0 < r) :
    DifferentiableAt ℝ P r ∧ DifferentiableAt ℝ Q r := by
  obtain ⟨D, hd, _⟩ := h (r • axis 2) (by rw [ray_norm hr]; exact hr)
  have d (i : Fin 4) :
      DifferentiableAt ℝ (fun t : ℝ => spinor P Q spinUp (t • axis 2) i) r := by
    have t := (hasDerivAt_pi.mp (hd 2) i).scomp_of_eq r
      ((hasDerivAt_id' r).sub_const r) (sub_self r).symm
    simpa only [Function.comp_def, ← add_smul, add_sub_cancel] using t.differentiableAt
  constructor
  · refine (differentiableAt_id.mul
      (Complex.reCLM.differentiableAt.comp r (d 0))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with t ht
    exact (ray_amplitudes P Q ht).1
  · refine (differentiableAt_id.neg.mul
      (Complex.imCLM.differentiableAt.comp r (d 2))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with t ht
    exact (ray_amplitudes P Q ht).2

theorem Eigen.radial (h : Eigen m E V (spinor P Q spinUp)) : Radial m E V P Q := by
  suffices ∀ r, 0 < r →
      HasDerivAt P (P r / r - (m + E - V r) * Q r) r ∧
      HasDerivAt Q ((E - m - V r) * P r - Q r / r) r from
    ⟨fun r hr => (this r hr).1, fun r hr => (this r hr).2⟩
  intro r hr
  obtain ⟨hp, hq⟩ := h.radial_diff hr
  have hx : 0 < ‖r • axis 2‖ := by rw [ray_norm hr]; exact hr
  obtain ⟨D, hd, he⟩ := h (r • axis 2) hx
  have eq : D = jet P Q spinUp (r • axis 2) (deriv P r) (deriv Q r) :=
    funext fun i => (hd i).unique
      (jet_deriv hx spinUp (by rw [ray_norm hr]; exact hp.hasDerivAt)
        (by rw [ray_norm hr]; exact hq.hasDerivAt) i)
  rw [eq, ← sub_eq_zero, residual m E _ P Q hx upper_up, ray_norm hr, ray_slash] at he
  have p := congrArg (fun u : Column => (u 2).im) he
  have q := congrArg (fun u : Column => (u 0).re) he
  refine ⟨hp.hasDerivAt.congr_deriv (sub_eq_zero.mp ?_),
    hq.hasDerivAt.congr_deriv (sub_eq_zero.mp ?_)⟩
  · simpa [spinUp, -Complex.ofReal_div, hr.ne'] using p
  · simpa [spinUp, -Complex.ofReal_div, hr.ne'] using q

theorem eigen_iff_radial : Eigen m E V (spinor P Q spinUp) ↔ Radial m E V P Q :=
  ⟨Eigen.radial, fun h => h.eigen upper_up⟩

theorem wrong_cartesian {a : ℝ} (m : ℝ) (ha : 0 < a) (hu : a < 1) (hne : E ≠ m * root a) :
    ¬ Eigen m E (point a) (spinor (ground m a) (small m a) spinUp) :=
  fun h => wrong_energy m ha hu hne h.radial

end Zitter.BoundElectron
