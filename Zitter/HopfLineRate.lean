/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfRate

/-!
# One complex coefficient for a whole field line

In a finite mode each homogeneous form acquires the same phase
on a Hopf line. The local sector product divided by the sum of
the squared norms cancels that phase. Its modulus never exceeds
one after the factor two is included.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

variable {σ γ : ℝ → Spacetime} {s : ℝ}

theorem hopfUnit_time (x : Spacetime) (s : ℝ) :
    hopfUnit (x + s • basis 0) = hopfUnit x := by
  simp [hopfUnit, lossDen, lossAxis, basis]

theorem hopfForm_time (k : ℕ) (p : Polynomial ℂ) (x : Spacetime) (s : ℝ) :
    hopfForm k p (x + s • basis 0) = hopfForm k p x := by
  simp [hopfForm, hopfU, hopfV, lossDen, basis]

theorem lossWave_amplitude (h : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2) :
    ∃ d : ℂ, ‖d‖ ≤ 1 ∧ ∀ (z : ℂ), ‖z‖ = 1 → ∀ (m : ℝ) (x : Spacetime),
      0 < waveCurrent (lossWave m (z*u) (z*v) x) 0 ∧
      currentRate (lossWave m (z*u) (z*v) x) =
        basis 0 + (massTurn d m (x 0)).re • hopfUnit x := by
  refine ⟨-2 * star u * v / ↑(‖u‖^2 + ‖v‖^2), ?_, fun z hz m w => ?_⟩
  · rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_star,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, div_le_iff₀ h]
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have a : ‖z*u‖^2 + ‖z*v‖^2 = ‖u‖^2 + ‖v‖^2 := by rw [norm_mul, norm_mul, hz, one_mul, one_mul]
  have b : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      hz, one_pow, Complex.ofReal_one]
  have e : -2 * star (z*u) * (z*v) = -2 * star u * v := by
    rw [star_mul]
    linear_combination -2 * star u * v * b
  constructor
  · rw [loss_density, a]
    exact mul_pos h (pow_pos (inv_pos.mpr (lossDen_pos _)) _)
  rw [lossWave_rate (a.trans_ne h.ne'), a, e]

theorem hopfPair_line {p p' : Polynomial ℂ}
    (pos : 0 < waveCurrent (hopfPair k p p' m x) 0) :
    ∃ (σ : ℝ → Spacetime) (z : ℂ), σ 0 = x ∧
      (∀ r, HasDerivAt σ (hopfUnit (σ r)) r) ∧ (∀ r, σ r 0 = x 0) ∧
      ‖z‖ ≤ 1 ∧ ∀ r t : ℝ,
        let w := σ r + (t-x 0) • basis 0
        0 < waveCurrent (hopfPair k p p' m w) 0 ∧
        currentRate (hopfPair k p p' m w) = basis 0 + (massTurn z m t).re • hopfUnit (σ r) := by
  obtain ⟨σ,e,d,a,h⟩ := hopfArc_exists x
  rw [hopfPair_density] at pos
  obtain ⟨z,hz,b⟩ := lossWave_amplitude (pos_of_mul_pos_left pos (by positivity))
  refine ⟨σ,z,e,d,a,hz,fun r t => ?_⟩
  dsimp only
  obtain ⟨u,k1,k2,k3⟩ := h r
  have r1 : (σ r + (t-x 0) • basis 0) 0 = t := by simp [a, basis]
  rw [hopfPair, hopfForm_time, hopfForm_time, hopfForm_phase k2 k3, hopfForm_phase k2 k3]
  have q := b (u^k) (by rw [norm_pow, k1, one_pow]) m (σ r + (t-x 0) • basis 0)
  rwa [r1, hopfUnit_time] at q

private theorem positive_hopf_line (hg : 0 ≤ g)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (pos : 0 < waveCurrent (ψ x) 0) :
    ∃ (σ : ℝ → Spacetime) (z : ℂ), σ 0 = x ∧
      (∀ r, HasDerivAt σ (hopfUnit (σ r)) r) ∧ (∀ r, σ r 0 = x 0) ∧
      ‖z‖ ≤ 1 ∧ ∀ r t : ℝ,
        let w := σ r + (t-x 0) • basis 0
        0 < waveCurrent (ψ w) 0 ∧
        currentRate (ψ w) = basis 0 + (massTurn z m t).re • hopfUnit (σ r) := by
  obtain ⟨hq,k,b⟩ := hopf_amplitude hψ (fun y => zero (slice t y)) charge
  rw [abs_of_nonneg hg] at b
  have c := (hopf_charge_static eq hψ zero 0 t).trans_ne charge
  have i := Integrable.of_integral_ne_zero ((profile_charge ψ 0).trans_ne c)
  rw [b] at eq zero
  obtain ⟨⟨p,r⟩,⟨_,_,e⟩,_⟩ :=
    (hopf_pair_classification hq m k ψ).mp ⟨hψ,eq,zero,i⟩
  rw [e] at pos ⊢
  exact hopfPair_line pos

theorem hopf_line_rate
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (pos : 0 < waveCurrent (ψ x) 0) :
    ∃ (σ : ℝ → Spacetime) (z : ℂ), σ 0 = x ∧
      (∀ r, HasDerivAt σ (hopfUnit (σ r)) r) ∧ (∀ r, σ r 0 = x 0) ∧
      ‖z‖ ≤ 1 ∧ ∀ r t : ℝ,
        let w := σ r + (t-x 0) • basis 0
        0 < waveCurrent (ψ w) 0 ∧
        currentRate (ψ w) = basis 0 + (massTurn z m t).re • hopfUnit (σ r) := by
  rcases le_total 0 g with h|h
  · exact positive_hopf_line h eq hψ zero charge pos
  obtain ⟨e,z⟩ := hopf_flip_full eq hψ zero
  obtain ⟨σ,v,i,d,j,hv,b⟩ := positive_hopf_line (neg_nonneg.mpr h) e (flip_smooth hψ) z
    ((flip_charge ψ t).trans_ne charge) (x := x) (by rwa [flip_density])
  refine ⟨σ,-v,i,d,j,by rwa [norm_neg],fun r t => ?_⟩
  have w := b r t
  dsimp only at w ⊢
  rw [flip_density] at w
  rw [massTurn, neg_mul, Complex.neg_re]
  exact ⟨w.1, hopf_flip_rate w.1.ne' w.2⟩

end Zitter.SelfField
