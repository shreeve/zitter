/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Laue

/-!
# P4 in Dirac's aether gauge

Hestenes 2025 (§VII–IX) fixes the gauge physically, following Dirac's 1951 proposal that the
potential is proportional to the velocity of an aether: `eA = ±mU` with `U` a unit
future-pointing vector (`c = 1`). The paper takes this to settle the gauge question.

`planeWave_P4_iff` says that along a plane wave in a constant potential `A₀` the frame obeys P4
with P2's frequency `2m/ħ` exactly when `e A₀·v = 0`. In Dirac's gauge `e A₀·v = ±m U·v`, and
`U·v > 0` for any two future-pointing unit vectors (`mdot_future_pos`). So P4 at `2m/ħ` fails in
that gauge (`planeWave_P4_diracGauge`), whatever the aether's velocity: the gauge Hestenes adopts
and the clock frequency `2m/ħ` of P2–P3 are incompatible for plane waves. The phase turns
at `2(m + eA·v)/ħ` (`eikonal_phase_rate`); in that gauge `eA·v = ±m U·v` with `U·v ≥ 1`
(`one_le_mdot_future`), so for `m, ħ > 0` the rate is `≤ 0` or `≥ 4m/ħ`.
-/

noncomputable section

namespace Zitter

/-- **Cauchy–Schwarz for the Minkowski product.** A future-pointing timelike vector and a
future-pointing vector that is timelike or lightlike have positive Minkowski product. -/
theorem mdot_pos_of_timelike {p k : Spacetime} (hp : 0 < Q p) (hk : 0 ≤ Q k) (hp0 : 0 < p 0)
    (hk0 : 0 < k 0) : 0 < mdot p k := by
  rw [Q_apply] at hp hk
  have cs : (p 1 * k 1 + p 2 * k 2 + p 3 * k 3) ^ 2 ≤
      (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
    nlinarith [sq_nonneg (p 1 * k 2 - p 2 * k 1), sq_nonneg (p 1 * k 3 - p 3 * k 1),
      sq_nonneg (p 2 * k 3 - p 3 * k 2)]
  have hlt : (p 1 * k 1 + p 2 * k 2 + p 3 * k 3) ^ 2 < (p 0 * k 0) ^ 2 := by
    have h1 : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 < p 0 ^ 2 := by nlinarith
    have h2 : k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 ≤ k 0 ^ 2 := by nlinarith
    have h3 : 0 ≤ k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by positivity
    have h4 : 0 < k 0 ^ 2 := by positivity
    calc _ ≤ _ := cs
      _ < p 0 ^ 2 * k 0 ^ 2 := by nlinarith
      _ = _ := by ring
  have := abs_lt_of_sq_lt_sq' hlt (by positivity)
  simp only [mdot]
  linarith [this.2]

/-- **Two future-pointing unit vectors have positive Minkowski product.** -/
theorem mdot_future_pos {U v : Spacetime} (hU : mdot U U = 1) (hv : mdot v v = 1)
    (hU0 : 0 < U 0) (hv0 : 0 < v 0) : 0 < mdot U v :=
  mdot_pos_of_timelike (by rw [← mdot_self, hU]; exact one_pos)
    (by rw [← mdot_self, hv]; exact zero_le_one) hU0 hv0

/-- **Reverse Cauchy–Schwarz.** Two future-pointing unit vectors have `U·v ≥ 1`. -/
theorem one_le_mdot_future {U v : Spacetime} (hU : mdot U U = 1) (hv : mdot v v = 1)
    (hU0 : 0 < U 0) (hv0 : 0 < v 0) : 1 ≤ mdot U v := by
  simp only [mdot] at *
  have cs : (U 1 * v 1 + U 2 * v 2 + U 3 * v 3) ^ 2 ≤
      (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (U 1 * v 2 - U 2 * v 1), sq_nonneg (U 1 * v 3 - U 3 * v 1),
      sq_nonneg (U 2 * v 3 - U 3 * v 2)]
  have hu1 : 1 ≤ U 0 := by nlinarith [sq_nonneg (U 1), sq_nonneg (U 2), sq_nonneg (U 3)]
  have hv1 : 1 ≤ v 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hab : 0 ≤ U 0 * v 0 - 1 := by nlinarith
  have hsq : (U 1 * v 1 + U 2 * v 2 + U 3 * v 3) ^ 2 ≤ (U 0 * v 0 - 1) ^ 2 := by
    have e1 : U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2 = U 0 ^ 2 - 1 := by linarith
    have e2 : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = v 0 ^ 2 - 1 := by linarith
    rw [e1, e2] at cs
    nlinarith [sq_nonneg (U 0 - v 0)]
  have := (abs_le_of_sq_le_sq' hsq hab).2
  linarith

/-- A rotor carries `γ₀` to a future-pointing unit vector. -/
theorem lorentz_basis0_unit {R : STA} (hR : R ∈ spinGroup Q) :
    mdot (lorentz hR (basis 0)) (lorentz hR (basis 0)) = 1 := by
  rw [mdot_lorentz]; simp [mdot, basis]

/-- **P4 fails in Dirac's aether gauge.** Let the plane wave `ψ = S R(2p·x/ħ)` solve the coupled
equation in a constant potential `A₀` with `e A₀ = c U`, `c ≠ 0`, where `U = Rγ₀R̃` is a unit
future-pointing velocity. Dirac's gauge is `c = ±m`. Then the frame along the worldline `x = τv`
never obeys P4 with `F = 0` and P2's frequency `2m/ħ`. -/
theorem planeWave_P4_diracGauge {S R : STA} (hS : S ∈ spinGroup Q) (hR : R ∈ spinGroup Q)
    {m ħ e c : ℝ} (hħ : ħ ≠ 0) (hc : c ≠ 0) {p A₀ : Spacetime}
    (h : DiracHestenesA m ħ e (fun _ => A₀) (planeWave S p ħ))
    (hA : e • A₀ = c • lorentz hR (basis 0)) :
    ¬ ZitterInField e m (2 * m / ħ) (fun _ => 0)
        (fun τ => planeWave S p ħ (τ • lorentz hS (basis 0))) := by
  rw [planeWave_P4_iff hS hħ h, ← mdot_smul_left, hA, mdot_smul_left]
  exact mul_ne_zero hc (mdot_future_pos (lorentz_basis0_unit hR) (lorentz_basis0_unit hS)
    (spin_orthochronous hR) (spin_orthochronous hS)).ne'

/-- **Non-vacuity of `planeWave_P4_diracGauge`.** Its hypotheses are jointly satisfiable: for
`e ≠ 0` and any rotor `R`, the plane wave with `p = m S γ₀ S̃ + e A₀` solves the coupled equation
in the constant potential `A₀ = (c/e) U`, and `e A₀ = c U`. -/
theorem diracGauge_exists {S R : STA} (hS : S ∈ spinGroup Q) (hR : R ∈ spinGroup Q)
    {m ħ e c : ℝ} (he : e ≠ 0) (hħ : ħ ≠ 0) :
    ∃ p A₀ : Spacetime, DiracHestenesA m ħ e (fun _ => A₀) (planeWave S p ħ) ∧
      e • A₀ = c • lorentz hR (basis 0) := by
  have hA : e • ((c / e) • lorentz hR (basis 0)) = c • lorentz hR (basis 0) := by
    rw [smul_smul, mul_div_cancel₀ c he]
  exact ⟨m • lorentz hS (basis 0) + e • ((c / e) • lorentz hR (basis 0)),
    (c / e) • lorentz hR (basis 0),
    (coupledWave_spin_iff hS hħ _ _).mpr (by rw [add_sub_cancel_right]), hA⟩

end Zitter
