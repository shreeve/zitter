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
and the clock frequency `2m/ħ` of P2–P3 are incompatible for plane waves. The phase then turns
at `2(m + eA·v)/ħ` (`eikonal_phase_rate`), which is `≤ 0` or `≥ 4m/ħ` in that gauge.
-/

noncomputable section

namespace Zitter

/-- **Two future-pointing unit vectors have positive Minkowski product.** -/
theorem mdot_future_pos {U v : Spacetime} (hU : mdot U U = 1) (hv : mdot v v = 1)
    (hU0 : 0 < U 0) (hv0 : 0 < v 0) : 0 < mdot U v := by
  simp only [mdot] at *
  have cs : (U 1 * v 1 + U 2 * v 2 + U 3 * v 3) ^ 2 ≤
      (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (U 1 * v 2 - U 2 * v 1), sq_nonneg (U 1 * v 3 - U 3 * v 1),
      sq_nonneg (U 2 * v 3 - U 3 * v 2)]
  have hlt : (U 1 * v 1 + U 2 * v 2 + U 3 * v 3) ^ 2 < (U 0 * v 0) ^ 2 := by
    have h1 : U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2 < U 0 ^ 2 := by nlinarith
    have h2 : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 < v 0 ^ 2 := by nlinarith
    have h3 : 0 ≤ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by positivity
    calc _ ≤ _ := cs
      _ < U 0 ^ 2 * v 0 ^ 2 := by nlinarith
      _ = _ := by ring
  have := abs_lt_of_sq_lt_sq' hlt (by positivity)
  linarith [this.2]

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

/-- The hypothesis `e A₀ = c U` is satisfiable: for the potential `A₀ = (m/e) U`, `e A₀ = m U`. -/
theorem diracGauge_exists {R : STA} (hR : R ∈ spinGroup Q) {m e : ℝ} (he : e ≠ 0) :
    e • ((m / e) • lorentz hR (basis 0)) = m • lorentz hR (basis 0) := by
  rw [smul_smul, mul_div_cancel₀ m he]

end Zitter
