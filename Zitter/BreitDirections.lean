/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BreitProjector

/-!
# Difference between transverse directions in the actual triangle

The two magnetic channels generally differ at a fixed real loop
momentum. The anisotropic part is a single quadratic polynomial,
odd under exchanging the transverse components.
-/

noncomputable section
namespace Zitter.Breit
open Vertex Complex Causal

variable {m b : ℝ}

set_option maxHeartbeats 2400000 in
-- Expand the four spin entries of the contracted numerator and cancel complex phases.
private theorem component_difference (hm : 0 < m) (b : ℝ) (r s : Spacetime) :
    alongZ (current m b (photonNumerator γhatUp m r s 2)) -
    alongY (current m b (photonNumerator γhatUp m r s 3)) =
    16 * b * h m b * ((r 2:ℂ) * s 2 - (r 3:ℂ) * s 3) := by
  have d := photon_reduce (standard_relativistic m) hm.ne' r s
  rw [gammaOf_standard] at d
  rw [d, d]
  simp [alongZ, alongY, current, shell, fermion, slash, breit, γhatUp, γhat, η,
    Matrix.mul_apply, Fin.sum_univ_four, real_smul, h, energy]
  ring_nf
  simp [I_sq]
  ring

/-- A normalized transverse reading, before averaging. -/
inductive Axis
  | y
  | z

def spin : Axis → ℝ → ℝ → Matrices → ℂ
  | .y => spinY
  | .z => spinZ

def orientation : Axis → ℂ
  | .y => -1
  | .z => 1

/-- Spin minus charge, using just one axis. -/
def directional (a : Axis) (m b : ℝ) (X : Matrices) :=
  (m : ℂ)^2 / (energy m b : ℂ)^2 * (spin a m b X - electric m b X)

theorem directional_basis (hm : 0 < m) (hb : 0 < b) (a : Axis) (F H : ℂ) :
    directional a m b (F • γhatUp + H • magnetic γhatUp m (breit m b - breit m (-b))) = H := by
  refine Eq.trans ?_ (excess_basis hm hb F H)
  obtain ⟨u,v⟩ := channels_basis hm hb F H
  cases a <;> simp only [directional, spin, excess, u, v, transverse_basis hm hb]

local notation "T" => triangle γhatUp m (breit m (-b)) (breit m b)

/-- The two directions differ pointwise in the actual loop. The
difference is a real polynomial independent of energy, mass and b. -/
theorem triangle_difference (hm : 0 < m) (hb : 0 < b) (l : Spacetime) :
    spinZ m b (T l) - spinY m b (T l) =
      4 * ((l 2:ℂ)^2 - (l 3:ℂ)^2) := by
  rw [spinZ_eq hm, spinY_eq hm, ← sub_div, triangle, triangle, component_difference hm]
  have w : (b:ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have u := h_ne hm b
  simp [breit]
  field_simp
  ring

/-- At a purely y-directed loop momentum no two complex numbers
reproduce the numerator even between the physical external legs. -/
theorem triangle_not_two_terms (hm : 0 < m) (hb : 0 < b) :
    ¬ ∃ F H : ℂ, ∀ i, current m b (T ![0,0,1,0] i) =
      current m b ((F • γhatUp + H • magnetic γhatUp m (breit m b - breit m (-b))) i) := by
  rintro ⟨F,H,e⟩
  have u := triangle_difference hm hb ![0,0,1,0]
  have v := (channels_basis hm hb F H).1.trans (channels_basis hm hb F H).2.symm
  rw [spinZ_eq hm, spinY_eq hm, e, e, ← spinZ_eq hm, ← spinY_eq hm, v, sub_self] at u
  norm_num at u

theorem directional_split (hm : 0 < m) (hb : 0 < b) (a : Axis) (l : Spacetime) :
    directional a m b (T l) = excess m b (T l) +
      orientation a * (2 * (m:ℂ)^2 / (energy m b : ℂ)^2) *
        ((l 2:ℂ)^2 - (l 3:ℂ)^2) := by
  have e := triangle_difference hm hb l
  cases a <;> simp only [directional, spin, excess, transverse, orientation,
    eq_add_of_sub_eq e] <;> ring

end Zitter.Breit
