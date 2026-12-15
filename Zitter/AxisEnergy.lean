/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FieldMoment

/-!
# Magnetic moment in total-energy units at definite angular momentum

Take m = 1 by the choice of units. The transverse kinetic term changes
the spin projection. The longitudinal term is controlled by the weighted
Coulomb integral Z with kernel n₃²/r. A Gordon identity for the averaged
azimuthal direction contains the same Z with a favorable sign.
-/

noncomputable section
namespace Zitter.SelfField
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ψ b t v : H} {g ω C Z N D M : ℝ}

/-- For a transverse kinetic operator that flips spin, its expectation is
twice a cross term. The input zTest is the longitudinal virial estimate
Kz ≥ −gZ. down is the spin-down component and flip the transverse kinetic
operator applied to the spin-up component. -/
theorem Balance.axial_kinetic (d : Balance ψ b t v 1 g ω) {Kz : ℝ}
    (down flip : H) (hN : ‖down‖ ^ 2 = N) (hF : ‖flip‖ ≤ ‖t‖)
    (split : ⟪ψ, t⟫ = Kz + 2 * ⟪down, flip⟫) (zTest : -g * Z ≤ Kz) :
    ⟪ψ, v⟫ / 2 ≤ ‖t‖^2 / 2 + 2*N + g*Z := by
  have c := (abs_real_inner_le_norm down flip).trans
    (mul_le_mul_of_nonneg_left hF (norm_nonneg down))
  linarith [d.virial, (abs_le.mp c).1, sq_nonneg (‖t‖ - 2*‖down‖)]

private theorem axial_estimate {P E U : ℝ} (hg : 0 < g) (small : g ≤ 1 / 137)
    (hp : 0 < P) (hP : P < 1 / 100) (hE : 99 / 100 < E)
    (h₁ : E ≤ 1) (defect : 1 - E ^ 2 ≤ 2 * P ^ 2)
    (hu : 0 < U) (work : U ≤ g * C) (cap : C ≤ P)
    (test : (1 - 2 * g) * P ^ 2 ≤ U / 2)
    (prob : 0 ≤ N ∧ N ≤ 1) (corr : 2 * D ^ 2 ≤ 1 - E ^ 2)
    (axis : U / 2 ≤ P ^ 2 / 2 + 2 * N + g * Z)
    (gordon : 2 * D ≤ -C - Z / 2 + 4 * P * ((1 - E) / 2) + 6 * P * N + 4 * g * P ^ 2) :
    E * |1 - N + g*D| < (E - U/2) * (1 - P^2/10) := by
  have pp := sq_pos_of_pos hp
  have gs : g^2 ≤ 1/10000 := by nlinarith
  have gp : g*P < 1/10000 := by nlinarith
  have up : 0 ≤ (1-E)/2 := by linarith
  have up' : (1-E)/2 ≤ P^2 := by nlinarith
  have u : U < 1/1000 := by nlinarith
  have z : 12/25*P^2 ≤ 2*N + g*Z := by
    linarith [mul_le_mul_of_nonneg_right small pp.le]
  have a : g*D ≤ -U/2 - g*Z/4 + P^2/100 + N/2 := by
    linarith [mul_le_mul_of_nonneg_left gordon hg.le, mul_le_mul_of_nonneg_right gs pp.le,
      mul_le_mul_of_nonneg_right gp.le prob.1, mul_le_mul_of_nonneg_right gp.le up, prob.1]
  have r : |1 - N + g*D| ≤ 1 - U/2 - 11/100*P^2 := by
    rw [abs_le]
    have ds : -1 ≤ D := by nlinarith [sq_nonneg E]
    constructor
    · nlinarith [prob.2, mul_le_mul_of_nonneg_left ds hg.le]
    · linarith
  have e := mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ E)
  linarith [mul_le_mul_of_nonneg_right hE.le pp.le, mul_le_mul_of_nonneg_right h₁ pp.le,
    mul_le_mul_of_nonneg_right u.le up, mul_nonneg hu.le pp.le]

/-- The moment magnitude in units |q|/(2|E|) is strictly less than one
when the axial virial and weighted Gordon estimates hold. E is the reduced
energy in units of m. N is the down-spin probability, D the moment
correction, Z the directional Coulomb integral. The input equation for M
uses canonical Jz = 1/2. The stronger axial hypotheses are essential to
this argument and are separate from the general quadratic ceiling. -/
theorem Balance.energy_moment (d : Balance ψ b t v 1 g ω)
    (hg : 0 < g) (small : g ≤ 1 / 137)
    (pair : 2 * ⟪ψ, v⟫ ^ 2 ≤ g ^ 2 * ‖t‖ ^ 2)
    (work : ⟪ψ, v⟫ ≤ g * C) (cap : C ≤ ‖t‖)
    (prob : 0 ≤ N ∧ N ≤ 1) (corr : 2 * D ^ 2 ≤ 1 - ⟪ψ, b⟫ ^ 2)
    (moment : ω * M = 1 - N + g * D)
    (axis : ⟪ψ, v⟫ / 2 ≤ ‖t‖ ^ 2 / 2 + 2 * N + g * Z)
    (gordon : 2 * D ≤ -C - Z / 2 + 4 * ‖t‖ * ((1 + ⟪ψ, b⟫) / 2) +
      6 * ‖t‖ * N + 4 * g * ‖t‖ ^ 2) :
    |⟪ψ, b⟫| * |M| < 1 - ‖t‖^2/10 := by
  obtain ⟨p, _, lo, hi⟩ := d.electron_bounds (by norm_num) hg.le small pair
  have hu := (d.sign (by linarith)).2
  have hω : ω < 0 := by linarith
  have hf := d.frequency.1
  have s : ⟪ψ, b⟫ < 0 := by linarith
  have lower := (d.window (by norm_num) (by linarith)).1
  have bnd : 1 - (-⟪ψ, b⟫)^2 ≤ 2*‖t‖^2 := by
    have e : (1 + 2*g)^2 ≤ 2 := by nlinarith
    linarith [d.scalar_defect, mul_le_mul_of_nonneg_right e (sq_nonneg ‖t‖)]
  have test : (1 - 2*g)*‖t‖^2 ≤ ⟪ψ, v⟫/2 := by
    linarith [d.kinetic_test, mul_lt_mul_of_pos_right lo hu]
  have a := axial_estimate hg small d.kinetic (by nlinarith) (by linarith) (by linarith)
    bnd hu work cap test prob (by simpa only [neg_sq] using corr : 2*D^2 ≤ 1 - (-⟪ψ,b⟫)^2)
    axis (by simpa only [sub_neg_eq_add] using gordon)
  rw [← moment, abs_mul, abs_of_neg hω, show -⟪ψ, b⟫ - ⟪ψ, v⟫/2 = -ω by linarith] at a
  rw [abs_of_neg s]
  apply (mul_lt_mul_iff_right₀ (neg_pos.mpr hω)).mp
  linarith

end Zitter.SelfField
