/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PairPhaseSpace

/-!
# The spin-weighted two-body density in the photon self-energy

The optical-theorem and transverse projection factors are external.
The trace is computed for every momentum direction. The phase-space
density is obtained by differentiation of the full momentum integral.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Vertex MeasureTheory Real Set Filter Topology

variable {C : Fin 4 → SpinMatrix 4} {m z E α : ℝ}

def outgoing (m : ℝ) (q : ThreeSpace) : Spacetime :=
  ![singleEnergy m ‖q‖, q 0, q 1, q 2]

def pairSpin (A : Fin 4 → SpinMatrix 4) (m : ℝ) (q : ThreeSpace) : ℝ :=
  pairTrace A m (outgoing m (-q)) (outgoing m q) /
    (3 * Q (outgoing m q + outgoing m (-q)))

/-- Optical-theorem convention e²/(2π) times the polarized state density. -/
def density (A : Fin 4 → SpinMatrix 4) (m α E : ℝ) : ℝ :=
  (4*π*α)/(2*π) * deriv (phaseVolume m (pairSpin A m)) E

theorem outgoing_shell (m : ℝ) (q : ThreeSpace) : Q (outgoing m q) = m^2 := by
  have a := EuclideanSpace.norm_sq_eq q
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at a
  simp only [outgoing, Q_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    singleEnergy, sq_sqrt (show 0 ≤ m^2 + ‖q‖^2 by positivity)]
  linarith

private def spinFactor (m r : ℝ) :=
  (2*m^2 + (2*singleEnergy m r)^2)*4 / (3*(2*singleEnergy m r)^2)

private theorem spin_radial (h : Relativistic C m) (hm : 0 < m) (q : ThreeSpace) :
    pairSpin (gammaOf C) m q = spinFactor m ‖q‖ := by
  have e : Q (outgoing m q + outgoing m (-q)) = (2*singleEnergy m ‖q‖)^2 := by
    simp [outgoing, Q_apply, two_mul]
  rw [pairSpin, pair_trace h hm.ne' (outgoing_shell _ _) (outgoing_shell _ _), e]
  unfold spinFactor
  norm_num

/-- The phase-space derivative at nonzero pair speed equals the
single-direction spin formula times the derived phase-space factor. -/
theorem density_cut (h : Relativistic C m) (hm : 0 < m) (hz : z ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    density (gammaOf C) m α (pairEnergy m z) = pairCut (gammaOf C) m α z := by
  have c : Continuous (spinFactor m) := by
    unfold spinFactor singleEnergy
    fun_prop (disch := intro; positivity)
  have e : (pairEnergy m z)^2 = pairRatio z*m^2 := by
    rw [pairEnergy, div_pow, sq_sqrt (speed_gap hz).le, pairRatio]
    ring
  rw [density, (phase_derivative hm hz c (spin_radial h hm)).deriv, spinFactor,
    energy_at_pair hm hz, e]
  unfold pairCut
  dsimp only
  rw [pair_trace h hm.ne' (breit_shell _ _) (breit_shell _ _), pair_invariant m hz]
  push_cast
  ring

theorem no_pair (hm : 0 < m) (hE : E < 2 * m) (A : Fin 4 → SpinMatrix 4) (α : ℝ) :
    density A m α E = 0 := by
  have d : HasDerivAt (phaseVolume m (pairSpin A m)) 0 E := by
    apply (hasDerivAt_const E (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hE] with s hs
    exact phase_closed hm hs.le _
  rw [density, d.deriv, mul_zero]

theorem pair_open (h : Relativistic C m) (hm : 0 < m) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hα : 0 < α) : 0 < density (gammaOf C) m α (pairEnergy m z) := by
  rw [density_cut h hm hz, pair_cut h hm hz]
  have a := hz.1
  have b : 0 < 3-z^2 := by linarith [speed_gap hz]
  positivity

/-- Full density with the logarithmic change of variables in s = E². -/
def densityWeight (A : Fin 4 → SpinMatrix 4) (m α z : ℝ) :=
  density A m α (pairEnergy m z) * deriv (fun u => log (pairRatio u * m^2)) z

theorem density_weight (h : Relativistic C m) (hm : 0 < m)
    (hz : z ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    densityWeight (gammaOf C) m α z = pairWeight (gammaOf C) m α z := by
  rw [densityWeight, density_cut h hm hz, (jacobian hm hz).deriv, pairWeight]

end Zitter.ElectronLoop
