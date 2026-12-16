/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RadialShell

/-!
# The radial system at first order in τ = 1 − ω²

In this file a dot denotes r times the radial derivative. Its value
at r is the derivative with respect to t of the profile at rt, at t = 1.
The coefficients below are the harmonics contributing to the first
variation of the magnetic moment. The mode projection and existence of
a differentiable branch are analytic inputs in the companion paper.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

/-- The seed uses f, z = rf', p, b = −ṗ and (r³c)' = r²b.
F and P are scalar monopoles, L and D their degree-two harmonics.
h multiplies sin θ cos θ, and B is r times the magnetic dipole mode.
The next slot after each response amplitude is its dotted derivative. -/
structure RadialResponse where
  f : ℝ
  z : ℝ
  p : ℝ
  b : ℝ
  c : ℝ
  F : ℝ
  G : ℝ
  P : ℝ
  Q : ℝ
  L : ℝ
  K : ℝ
  D : ℝ
  E : ℝ
  h : ℝ
  k : ℝ
  B : ℝ
  C : ℝ

namespace RadialResponse

/-- Projection of the azimuthal upper-slot variation, times 2r. -/
def transverse (s : RadialResponse) : ℝ :=
  s.G - s.K / 5 - 3 * s.L / 5 - s.k / 5 - 3 * s.h / 5 -
    s.b * s.f / 2 + (1 - 2 * s.p) * s.z / 4

/-- Dipole of the current variation, times r. -/
def dipole (s : RadialResponse) : ℝ :=
  s.z * (s.F - s.L / 5) + s.f * s.transverse - s.z * s.h / 5

/-- The radial vector field. The magnetic potential at order zero is
p' sin θ / 2, already substituted in the forcing terms. -/
def rate (r : ℝ) (s : RadialResponse) : RadialResponse where
  f := s.z
  z := -s.z + r ^ 2 * (1 - 2 * s.p) * s.f
  p := -s.b
  b := r ^ 2 * s.f ^ 2 - s.b
  c := s.b - 3 * s.c
  F := s.G
  G := -s.G + r ^ 2 * ((1 - 2 * s.p) * s.F - 2 * s.P * s.f +
      (s.p - s.p ^ 2) * s.f + s.f ^ 3 / 3) - s.b * s.z / 2
  P := s.Q
  Q := -s.Q - 2 * r ^ 2 * s.f * s.F - s.z ^ 2 / 4
  L := s.K
  K := -s.K + (6 + r ^ 2 * (1 - 2 * s.p)) * s.L -
      2 * r ^ 2 * s.D * s.f + (3 * s.b - r ^ 2 * s.f ^ 2) * s.f / 3
  D := s.E
  E := -s.E + 6 * s.D - 2 * r ^ 2 * s.f * s.L
  h := s.k
  k := -s.k + (6 + r ^ 2 * (1 - 2 * s.p)) * s.h +
      (3 * s.b - r ^ 2 * s.f ^ 2) * s.f / 2
  B := s.C
  C := s.C + 2 * s.B - r ^ 2 * s.dipole

/-- First-order response equations including the seed. The normalization
and the boundary conditions enter at the integral step. -/
structure Follows (s : ℝ → RadialResponse) (r : ℝ) : Prop where
  df : HasDerivAt (fun t => (s (r * t)).f) (rate r (s r)).f 1
  dz : HasDerivAt (fun t => (s (r * t)).z) (rate r (s r)).z 1
  dp : HasDerivAt (fun t => (s (r * t)).p) (rate r (s r)).p 1
  db : HasDerivAt (fun t => (s (r * t)).b) (rate r (s r)).b 1
  dc : HasDerivAt (fun t => (s (r * t)).c) (rate r (s r)).c 1
  dF : HasDerivAt (fun t => (s (r * t)).F) (rate r (s r)).F 1
  dG : HasDerivAt (fun t => (s (r * t)).G) (rate r (s r)).G 1
  dP : HasDerivAt (fun t => (s (r * t)).P) (rate r (s r)).P 1
  dQ : HasDerivAt (fun t => (s (r * t)).Q) (rate r (s r)).Q 1
  dL : HasDerivAt (fun t => (s (r * t)).L) (rate r (s r)).L 1
  dK : HasDerivAt (fun t => (s (r * t)).K) (rate r (s r)).K 1
  dD : HasDerivAt (fun t => (s (r * t)).D) (rate r (s r)).D 1
  dE : HasDerivAt (fun t => (s (r * t)).E) (rate r (s r)).E 1
  dh : HasDerivAt (fun t => (s (r * t)).h) (rate r (s r)).h 1
  dk : HasDerivAt (fun t => (s (r * t)).k) (rate r (s r)).k 1
  dB : HasDerivAt (fun t => (s (r * t)).B) (rate r (s r)).B 1
  dC : HasDerivAt (fun t => (s (r * t)).C) (rate r (s r)).C 1

/-- Non-vacuity of the differential system away from the origin.
The vacuum admits a Coulomb tail. Holding that potential fixed while
keeping its prescribed nonzero radial field violates the p equation. -/
theorem radial_response_examples :
    let s : ℝ → RadialResponse := fun r =>
      ⟨0, 0, 1 / r, 1 / r, 1 / r / 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    (∀ r, 0 < r → Follows s r) ∧ ¬Follows (fun _ => s 1) 1 := by
  intro s
  constructor
  · intro r hr
    have h : HasDerivAt (fun t => 1 / (r * t)) (-(1 / r)) (1 : ℝ) := by
      convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).div
        ((hasDerivAt_id' (1 : ℝ)).const_mul r) (by simpa using hr.ne') using 1
      field_simp
      ring
    have hc := h.div_const 2
    constructor <;> simp only [s, rate, dipole, transverse, zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_pow (by decide : (3:ℕ) ≠ 0), neg_zero, mul_zero, sub_zero, zero_sub,
      add_zero, zero_div]
    all_goals first | exact hasDerivAt_const _ _ | exact h | apply hc.congr_deriv; ring
  · intro e
    have h := e.dp.unique (hasDerivAt_const (1:ℝ) (s 1).p)
    norm_num [rate, s] at h

end RadialResponse
end Zitter.SelfField
