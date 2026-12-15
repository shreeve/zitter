/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialRuler

/-!
# A first stop need not be a different spatial point

At a lightlike crossing the signed travel before reversal has
magnitude 1/(2m). Counting complete turns gives the exact criterion
for the stop to coincide with the starting point. Knowing just the
two endpoints can lose the number of turns.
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

theorem spatialSeparation_zero_iff {w : Spacetime} :
    spatialSeparation x w = 0 ↔ ∀ i : Fin 3, x i.succ = w i.succ := by
  rw [spatialSeparation, radius3_zero_iff, funext_iff]
  simp only [Pi.zero_apply, sub_eq_zero, eq_comm]

theorem hopfChord_close (hx : hopfU x ≠ 0) (hs : 0 < s) :
    hopfChord x s = 0 ↔ ∃ n : ℕ, 0 < n ∧ ‖hopfU x‖ * s = 2 * π * n := by
  have k := norm_pos_iff.mpr hx
  simp only [hopfChord, ite_eq_right hx, div_eq_zero_iff, k.ne', or_false, mul_eq_zero,
    two_ne_zero, false_or, abs_eq_zero]
  constructor
  · intro e
    obtain ⟨n,h⟩ := sin_eq_zero_iff.mp e
    have pos : 0 < (n:ℝ) := pos_of_mul_pos_left
      (h.symm ▸ (by positivity : 0 < ‖hopfU x‖ * s / 2)) pi_pos.le
    have a : 0 < n := by exact_mod_cast pos
    refine ⟨n.toNat, by omega, ?_⟩
    rw [show (n.toNat:ℝ) = n by exact_mod_cast Int.toNat_of_nonneg a.le]
    linarith
  rintro ⟨n,_,e⟩
  rw [e, show 2 * π * n / 2 = n * π by ring, sin_nat_mul_pi]

theorem hopf_stop_coincides (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) (stop : FirstStop γ s r) :
    (∀ i : Fin 3, γ s i.succ = γ r i.succ) ↔
      ∃ n : ℕ, 0 < n ∧ ‖hopfU (γ s)‖ / (2*m) = 2 * π * n := by
  rw [← spatialSeparation_zero_iff, hopf_stop_chord hm eq hψ zero charge path light stop]
  by_cases hx : hopfU (γ s) = 0
  · simp only [hopfChord, hx, norm_zero, ↓reduceIte, abs_eq_zero, zero_div]
    constructor
    · intro e
      exact False.elim ((by positivity : 0 < 1 / (2*m)).ne' e)
    rintro ⟨n,hn,h⟩
    exact False.elim ((by positivity : 0 < 2 * π * n).ne h)
  rw [hopfChord_close hx (by positivity), ← mul_div_assoc, mul_one]

theorem hopf_stop_straight (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) (stop : FirstStop γ s r) (axis : hopfU (γ s) = 0) :
    spatialSeparation (γ s) (γ r) = 1 / (2*m) := by
  rw [hopf_stop_chord hm eq hψ zero charge path light stop]
  simp [hopfChord, axis, abs_of_pos hm]

theorem hopf_stop_inverse (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) (path : ∀ r, CurrentStep ψ γ r)
    (light : Q (waveCurrent (ψ (γ s))) = 0) (stop : FirstStop γ s r)
    (off : hopfU (γ s) ≠ 0) (short : ‖hopfU (γ s)‖ / (2 * m) ≤ π) :
    let κ := ‖hopfU (γ s)‖
    let D := spatialSeparation (γ s) (γ r)
    m = κ / (4 * arcsin (κ * D / 2)) := by
  let κ := ‖hopfU (γ s)‖
  have p : 0 < κ := norm_pos_iff.mpr off
  have a : 0 < κ * (1 / (2*m)) / 2 := by positivity
  have b : κ * (1 / (2*m)) / 2 ≤ π/2 := by
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right short (by norm_num)
  have j := sin_pos_of_pos_of_lt_pi a (by linarith [pi_pos])
  dsimp only
  rw [hopf_stop_chord hm eq hψ zero charge path light stop]
  simp only [hopfChord, ite_eq_right off]
  rw [abs_of_pos j, mul_div_cancel₀ _ p.ne', mul_div_cancel_left₀ _ two_ne_zero,
    arcsin_sin (by linarith [pi_pos]) b]
  unfold κ at p ⊢
  field_simp
  ring

end Zitter.SelfField
