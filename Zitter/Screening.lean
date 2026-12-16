/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PoissonTests

/-!
# Consequences of the magnetic cancellation

The weak Poisson tests imply a fourth-power bound. It extends the sign and
zero-mass tests to g⁴ < 2, far beyond the electron coupling. The result
requires a normalized, isolated stationary configuration in the gauge with
potentials vanishing at infinity.
-/

noncomputable section
namespace Zitter.SelfField
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ψ b t v : H} {m g ω C : ℝ}

/-- Assemble the Hilbert-space balance from the stationary equation, the
dilation test, the pair Coulomb estimate and the two integrated estimates
on work and squared norm. C is the mean scalar potential before coupling. -/
theorem screened_balance (hψ : ‖ψ‖ = 1) (hb : ‖b‖ = 1) (ht : 0 < ‖t‖)
    (anti : ⟪t, b⟫ = 0) (eq : t + m • b + v = ω • ψ)
    (critical : HasDerivAt (compressedEnergy m ⟪ψ, b⟫ ⟪ψ, t⟫ ⟪ψ, v⟫) 0 1)
    (hg : 0 ≤ g) (pair : 2 * C ^ 2 ≤ ‖t‖ ^ 2)
    (work : 0 ≤ ⟪ψ, v⟫ ∧ ⟪ψ, v⟫ ≤ g * C)
    (square : ‖v‖ ^ 2 ≤ g ^ 2 * ‖t‖ * C) :
    Balance ψ b t v m g ω ∧
    2 * ⟪ψ, v⟫^2 ≤ g^2 * ‖t‖^2 ∧ 2 * ‖v‖^4 ≤ g^4 * ‖t‖^4 := by
  have hC : C ≤ ‖t‖ := by nlinarith [sq_nonneg C]
  have hv : ‖v‖ ≤ g * ‖t‖ := by
    have e := square.trans (mul_le_mul_of_nonneg_left hC (by positivity))
    nlinarith [mul_nonneg hg ht.le]
  refine ⟨⟨hψ, hb, ht, anti, eq, critical, work.1, by nlinarith⟩, ?_, ?_⟩
  · linarith [pow_le_pow_left₀ work.1 work.2 2, mul_le_mul_of_nonneg_left pair (sq_nonneg g)]
  · linarith [pow_le_pow_left₀ (sq_nonneg _) square 2,
      mul_le_mul_of_nonneg_left pair (by positivity : 0 ≤ g^4 * ‖t‖^2)]

theorem Balance.screened_sign (d : Balance ψ b t v m g ω) (hg : g ^ 4 < 2)
    (screen : 2 * ‖v‖ ^ 4 ≤ g ^ 4 * ‖t‖ ^ 4) :
    ω < 0 ∧ 0 < ⟪ψ, v⟫ := by
  have hv : ‖v‖ < ‖t‖ := by
    by_contra! bad
    linarith [pow_le_pow_left₀ (norm_nonneg _) bad 4,
      mul_lt_mul_of_pos_right hg (pow_pos d.kinetic 4)]
  have e := congrArg (fun x => ⟪t, x⟫) d.equation
  simp only [inner_add_right, real_inner_smul_right, d.anti, real_inner_self_eq_norm_sq,
    real_inner_comm ψ t, d.virial] at e
  have h : 0 < -ω * ⟪ψ, v⟫ := by
    linarith [mul_lt_mul_of_pos_left hv d.kinetic, (abs_le.mp (abs_real_inner_le_norm t v)).1]
  have hw := pos_of_mul_pos_left h d.interaction
  exact ⟨neg_pos.mp hw, pos_of_mul_pos_right h hw.le⟩

/-- The field alone cannot generate a stationary state at zero bare mass
in the screened range. In this convention the coupling is q²/(4π). -/
theorem no_massless_screened (hg : g ^ 4 < 2)
    (screen : 2 * ‖v‖ ^ 4 ≤ g ^ 4 * ‖t‖ ^ 4) : ¬ Balance ψ b t v 0 g ω := by
  intro d
  obtain ⟨hw, hu⟩ := d.screened_sign hg screen
  linarith [d.frequency.1]

/-- An independent check of the frequency and momentum using the
square of the free Hamiltonian. The potential acts on the right side. -/
theorem Balance.gap_identity (d : Balance ψ b t v m g ω) :
    m^2 - ω^2 = ‖v‖^2 - 2*ω*⟪ψ, v⟫ - ‖t‖^2 := by
  have h : t + m • b = ω • ψ - v := eq_sub_of_add_eq d.equation
  have e := congrArg (fun z => ‖z‖^2) h
  simp only [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    d.anti, norm_smul, d.beta, d.unit, mul_one, Real.norm_eq_abs, sq_abs] at e
  linarith

/-- At a stationary balance the compression energy is exactly flat. This
does not say the compressed wave solves the equation at the original mass. -/
theorem Balance.flat (d : Balance ψ b t v m g ω) (r : ℝ) :
    compressedEnergy m ⟪ψ, b⟫ ⟪ψ, t⟫ ⟪ψ, v⟫ r = m * ⟪ψ, b⟫ := by
  rw [compressedEnergy, d.virial]
  ring

/-- A quantitative relation between the decay scale in the free resolvent
and the momentum. In the electron regime the squared ratio is close to three.
No tail asymptotics are assumed or concluded here. -/
theorem Balance.gap_bound (d : Balance ψ b t v m g ω) (hg : g ≤ 1 / 137) :
    29/10 * ‖t‖^2 < m^2 - ω^2 ∧ m^2 - ω^2 < 31/10 * ‖t‖^2 := by
  have e := congrArg (fun x => ⟪t, x⟫) d.equation
  simp only [inner_add_right, real_inner_smul_right, d.anti, real_inner_self_eq_norm_sq,
    real_inner_comm ψ t, d.virial] at e
  obtain ⟨l, h⟩ := abs_le.mp (abs_real_inner_le_norm t v)
  have bound : ‖v‖ ≤ (2/137) * ‖t‖ := by
    nlinarith [d.potential, d.kinetic]
  have tpos := sq_pos_of_pos d.kinetic
  have trop := mul_le_mul_of_nonneg_left bound d.kinetic.le
  have vp := pow_le_pow_left₀ (norm_nonneg _) bound 2
  constructor <;> linarith [d.gap_identity, sq_nonneg ‖v‖]

end Zitter.SelfField
