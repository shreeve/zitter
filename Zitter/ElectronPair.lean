/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Schwinger

/-!
# The two-particle contribution to the photon spectrum

Take the standard two-body unitarity rule for a unit-charge Dirac field.
Its normalization includes the integrated two-body phase space z/(8π)
and the factor 1/(2π) from the discontinuity. The spin sum, transversality,
mass dependence and change of variables are checked here.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Vertex Real Set

variable {C : Fin 4 → SpinMatrix 4} {m z α : ℝ}

/-- Spectral mass squared divided by m², at center-of-mass speed z. -/
def pairRatio (z : ℝ) := 4/(1-z^2)

/-- Magnitude of the electron's three-momentum. -/
def pairMomentum (m z : ℝ) := m*z / √(1-z^2)

theorem speed_gap (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < 1-z^2 := by
  nlinarith [hz.1,hz.2]

theorem pair_threshold (hz : z ∈ Ioo (0 : ℝ) 1) : 4 < pairRatio z := by
  rw [pairRatio, lt_div_iff₀ (speed_gap hz)]
  linarith [sq_pos_of_pos hz.1]

theorem pair_invariant (m : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
    Q (breit m (pairMomentum m z) + breit m (-pairMomentum m z)) = pairRatio z*m^2 := by
  have e (b : ℝ) : Q (breit m b + breit m (-b)) = 4*(m^2 + b^2) := by
    simp [Q_apply, breit]
    nlinarith [sq_sqrt (show 0 ≤ m^2 + b^2 by positivity)]
  rw [e, pairMomentum, div_pow, sq_sqrt (speed_gap hz).le, pairRatio]
  have d := speed_gap hz
  field_simp
  ring

/-- Logarithmic Jacobian ds/s in the speed variable. -/
theorem jacobian (hm : 0 < m) (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => log (pairRatio u * m^2)) (2*z/(1-z^2)) z := by
  have d := speed_gap hz
  have h := ((hasDerivAt_const z (4 : ℝ)).div
    ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id' z).fun_pow 2)) d.ne').mul_const (m^2)
  unfold pairRatio
  refine (h.log (show 4/(1-z^2)*m^2 ≠ 0 by positivity)).congr_deriv ?_
  simp only [Pi.div_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Two-body cut per ds/s. Physical inputs are e² = 4πα, the cut rule,
phase-space normalization, and the transverse projection 1/(3s). -/
def pairCut (A : Fin 4 → SpinMatrix 4) (m α z : ℝ) : ℝ :=
  let b := pairMomentum m z
  let p := breit m (-b)
  let k := breit m b
  (4*π*α)/(2*π) * (z/(8*π)) * (pairTrace A m p k / (3*Q (k+p)))

/-- The spectral density follows from the crossed vertex trace. -/
theorem pair_cut (h : Relativistic C m) (hm : 0 < m) (hz : z ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    pairCut (gammaOf C) m α z = α/(3*π)*z*(3-z^2)/2 := by
  unfold pairCut
  dsimp only
  rw [pair_trace h hm.ne' (breit_shell _ _) (breit_shell _ _), pair_invariant m hz]
  have d := speed_gap hz
  have p := pi_pos
  unfold pairRatio
  push_cast
  field_simp
  ring

/-- Pair-production weight including the logarithmic Jacobian. -/
def pairWeight (A : Fin 4 → SpinMatrix 4) (m α z : ℝ) :=
  pairCut A m α z * (2*z/(1-z^2))

/-- Coupling-free weight in units α/(3π). Its integral alone is divergent. -/
def spectral (z : ℝ) := z^2*(3-z^2)/(1-z^2)

theorem pair_weight (h : Relativistic C m) (hm : 0 < m) (hz : z ∈ Ioo (0 : ℝ) 1)
    (α : ℝ) :
    pairWeight (gammaOf C) m α z = α/(3*π) * spectral z := by
  rw [pairWeight, pair_cut h hm hz, spectral]
  ring

theorem spectral_pos (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < spectral z :=
  div_pos (mul_pos (sq_pos_of_pos hz.1) (by linarith [speed_gap hz])) (speed_gap hz)

end Zitter.ElectronLoop
