/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundContrast

/-!
# A sharp gap from four positions at one time

A common unknown reading at all four sites gives scatter zero.
At the second round strength it lies between 1/2 and 2. Thus
the four-vector is separated from every constant record by
at least 1/√2 in Euclidean distance.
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

theorem scatter_bounds {ψ : Spinor} (h : threeCorrelation ψ t t = 1)
    (p : hopfSpeed (ψ (slice t ![1, 0, 0])) (slice t ![1, 0, 0]) =
      -hopfSpeed (ψ (slice t 0)) (slice t 0)) :
    1/2 ≤ probeScatter ψ t ∧ probeScatter ψ t ≤ 2 := by
  rw [scatter_formula h p]
  simp only [threeCorrelation, ← sq] at h
  let v := fun y => hopfSpeed (ψ (slice t y)) (slice t y)
  change v 0 ^ 2 + v balancePoint ^ 2 + v quadraturePoint ^ 2 = 1 at h
  change 1/2 ≤ 1/2 + 3/2 * v 0 ^ 2 + (v balancePoint - v quadraturePoint) ^ 2 / 4 ∧
    1/2 + 3/2 * v 0 ^ 2 + (v balancePoint - v quadraturePoint) ^ 2 / 4 ≤ 2
  constructor
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  nlinarith [sq_nonneg (v balancePoint + v quadraturePoint), sq_nonneg (v balancePoint),
    sq_nonneg (v quadraturePoint)]

theorem scatter_distance (ψ : Spinor) (t c : ℝ) :
    let v := fun y => hopfSpeed (ψ (slice t y)) (slice t y)
    probeScatter ψ t ≤ (v 0-c)^2 + (v balancePoint-c)^2 +
      (v quadraturePoint-c)^2 + (v ![1, 0, 0]-c)^2 := by
  let v := fun y => hopfSpeed (ψ (slice t y)) (slice t y)
  have p := sq_nonneg (v 0 + v balancePoint + v quadraturePoint + v ![1,0,0] - 4*c)
  unfold v at p
  simp only [probeScatter]
  linear_combination p/4

theorem round_scatter
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) (s : ℝ) :
    (|g| = 3 ∧ probeScatter ψ s = 0) ∨
    (|g| = 5 ∧ 1/2 ≤ probeScatter ψ s ∧ probeScatter ψ s ≤ 2) := by
  have z (y) := zero (slice t y)
  have c := charge.trans_ne one_ne_zero
  obtain ⟨hq,k,hg⟩ := hopf_amplitude hψ z c
  have hn : g ≠ 0 := abs_pos.mp (by rw [hg]; positivity)
  have i := Integrable.of_integral_ne_zero ((profile_charge _ _).trans_ne c)
  have r := (radial_shell_iff hq hn hψ z i).mpr ⟨P,shell⟩
  rcases (hopf_round_amplitude hψ z c r).2 with h|h
  · exact .inl ⟨h,scatter_uniform (hopf_three_uniform h eq hψ zero c s)⟩
  obtain ⟨a,_,_,w⟩ := round_readings h eq hψ zero charge shell s s
  rw [sub_self, mul_zero, cos_zero] at a
  refine .inr ⟨h,scatter_bounds a ?_⟩
  rw [w, w, hopfBloch_opposite, inner_neg_right]

theorem unitary_scatter_formula {a b c d : ℂ}
    (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (m t : ℝ) :
    let v := fun y => hopfSpeed (hopfMix m a b c d (slice t y)) (slice t y)
    probeScatter (hopfMix m a b c d) t =
      1/2 + 3/2 * v 0 ^ 2 + (v balancePoint - v quadraturePoint) ^ 2 / 4 := by
  apply scatter_formula (unitary_readings_length h m t)
  rw [unitary_velocity_field h, unitary_velocity_field h, hopfBloch_opposite, inner_neg_right]
  rfl

theorem rotatedPair_one_origin (θ t : ℝ) : hopfSpeed (rotatedPair 1 θ (slice t 0)) (slice t 0) =
    -sin (2*θ) * cos (2*t) := by
  rw [rotatedPair, ← unitary_dipole (unitary_rotation _)]
  change 3 * (∫ y, dipoleDensity (rotatedPair 1 θ) t y) = _
  rw [rotatedPair_dipole, mul_one]
  ring

theorem rotatedPair_one_quadrature (θ t : ℝ) : hopfSpeed (rotatedPair 1 θ (slice t quadraturePoint))
    (slice t quadraturePoint) = -sin (2*t) := by
  have b : star (sin θ : ℂ) * (-(sin θ : ℂ)) - star (cos θ : ℂ) * cos θ = -1 := by
    rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_one,
      ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    nlinarith [sin_sq_add_cos_sq θ]
  rw [rotatedPair, unitary_quadrature (unitary_rotation _), b, mul_one, mul_neg_one,
    mul_neg, Complex.neg_re, Complex.mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem scatter_examples :
    probeScatter 0 0 = 0 ∧ probeScatter (rotatedPair 1 0) (π/8) = 1/2 ∧
    probeScatter (rotatedPair 1 (π/4)) 0 = 2 := by
  have w (θ t : ℝ) : probeScatter (rotatedPair 1 θ) t =
      1/2 + 3/2 * (-sin (2*θ) * cos (2*t))^2 +
        (-(cos (2*θ) * cos (2*t)) - -sin (2*t))^2/4 := by
    have u := unitary_scatter_formula (unitary_rotation θ) 1 t
    change probeScatter (rotatedPair 1 θ) t = _ at u
    rw [u]
    let v := fun y => hopfSpeed (rotatedPair 1 θ (slice t y)) (slice t y)
    change 1/2 + 3/2 * v 0 ^ 2 + (v balancePoint - v quadraturePoint) ^ 2 / 4 = _
    simp only [v, rotatedPair_one_origin, rotatedPair_one_quadrature,
      rotatedPair_at_balance, mul_one]
  refine ⟨by simp [probeScatter, hopfSpeed, waveCurrent], ?_, ?_⟩
  · rw [w, show 2*(π/8) = π/4 by ring, sin_pi_div_four, cos_pi_div_four]
    norm_num
  rw [w, show 2*(π/4) = π/2 by ring]
  norm_num

end Zitter.SelfField
