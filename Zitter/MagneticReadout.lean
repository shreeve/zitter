/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Schwinger

/-!
# From the Pauli coefficient to the electron's magnetic response

Use a spin-up Breit matrix element with spatial momenta ±b along x and
transverse current along y. The tree-level current provides a nonzero
reference at b > 0. Its response per charge is b/m. The magnetic ratio
is measured in Dirac magnetons, using the positive g convention.
-/

noncomputable section
namespace Zitter.Vertex
open Real Filter Topology

variable {m b α : ℝ}

/-- Imaginary spin-up matrix element of the transverse current, with both
external legs unnormalized. The same normalization is used for the charge. -/
def spinCurrent (m b : ℝ) (X : SpinMatrix 4) : ℝ :=
  (shell γhatUp m (breit m (-b)) (breit m b) X 0 0).im

/-- Real spin-up matrix element of the point charge. -/
def pointCharge (m b : ℝ) : ℝ :=
  (shell γhatUp m (breit m (-b)) (breit m b) (γhatUp 0) 0 0).re

set_option maxHeartbeats 1200000 in
-- Expand two spin-summed entries in the standard representation.
/-- Unit charge and unit Dirac response have relative weight b/m in this channel. -/
theorem breit_entries (m b : ℝ) :
    spinCurrent m b (γhatUp 2) = 2*b*(√(m^2 + b^2) + m) ∧
    pointCharge m b = 2*m*(√(m^2 + b^2) + m) := by
  have sq := Real.sq_sqrt (show 0 ≤ m^2 + b^2 by positivity)
  simp [spinCurrent, pointCharge, shell, fermion, slash, breit, γhatUp, γhat, η,
    Matrix.mul_apply, Fin.sum_univ_four, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  constructor
  · ring
  · nlinarith

/-- For b > 0 this channel distinguishes the two spin responses. Dividing by
the Dirac value at b = 0 would instead lose both. -/
theorem breit_reference (hm : 0 < m) (hb : 0 < b) :
    0 < pointCharge m b ∧ 0 < spinCurrent m b (γhatUp 2) ∧
    spinCurrent m b (γhatUp 2) / pointCharge m b = b / m := by
  rw [(breit_entries m b).1, (breit_entries m b).2]
  exact ⟨by positivity, by positivity, by field_simp⟩

/-- Transverse moment in Dirac units, normalized using the free electric
matrix element. F is the Dirac form factor and H is the Pauli form factor. -/
def spinResponse (m b F H : ℝ) : ℝ :=
  m / b * spinCurrent m b
    (F • γhatUp 2 + H • magnetic γhatUp m (breit m b - breit m (-b)) 2) / pointCharge m b

theorem spin_response (hm : 0 < m) (hb : 0 < b) (F H : ℝ) :
    spinResponse m b F H = F + H := by
  have e := magnetic_gordon (standard_relativistic m) hm.ne'
    (breit_shell m (-b)) (breit_shell m b) 2
  rw [gammaOf_standard, show breit m (-b) 2 + breit m b 2 = 0 by simp [breit],
    zero_div, zero_smul, sub_zero] at e
  have scale : spinCurrent m b
      (F • γhatUp 2 + H • magnetic γhatUp m (breit m b - breit m (-b)) 2) =
      (F+H) * spinCurrent m b (γhatUp 2) := by
    unfold spinCurrent
    rw [map_add, map_smul, map_smul, e, ← add_smul]
    simp [Complex.real_smul]
  rw [spinResponse, scale, (breit_entries m b).1, (breit_entries m b).2]
  field_simp

/-- On-shell charge normalization is the physical assumption F → 1.
The spin-channel limit then gives g/2 at one loop. -/
theorem schwinger_spin (hm : 0 < m) (α : ℝ) {F : ℝ → ℝ}
    (charge : Tendsto F (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun b : ℝ => spinResponse m b (F b)
      (vertexIntegral γhatUp m (4*π*α) 0 (breit m (-b)) (breit m b)))
      (𝓝[>] 0) (𝓝 (1 + α/(2*π))) := by
  refine (charge.add ((schwinger_iff hm α _).mpr rfl)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (spin_response hm (show 0 < b from hb) _ _).symm

end Zitter.Vertex
