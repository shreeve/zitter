/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PolarChannel
import Zitter.AxialColumn

/-!
# Static Dirac columns with varying spin direction

A real unit Pauli column (c,s) tilts the spin in the xz plane.
The lower pair is in phase quadrature with the upper pair. The
current stays at rest while the spin direction varies in space.
The field is prescribed, with charge coupling one.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {m c s f g b k t u v r X Y Z T h d : ℝ} {x : Spacetime} {y : Space}

/-- The four factors are real. In the normalized column they are
the cosines and sines of the chiral and spin angles respectively. -/
def bendColumn (f g c s : ℝ) : Col :=
  ![↑(f * c), ↑(f * s), Complex.I * ↑(g * c), Complex.I * ↑(g * s)]

/-- X, Y, Z are logarithmic derivatives of the joint amplitude.
u and v differentiate the chiral and spin angles in z. -/
def bendDerivative (f g c s X Y Z u v : ℝ) (i : Fin 4) : Col :=
  ![0, X, Y, Z] i • bendColumn f g c s +
    basis i 3 • (u • bendColumn (-g) f c s + v • bendColumn f g (-s) c)

/-- Scalar and vector potential constructed from the local derivatives. -/
def bendField (m f g c s X Y Z u v : ℝ) : Spacetime :=
  ![u - m * (f ^ 2 - g ^ 2), (c ^ 2 - s ^ 2) * Y,
    -(c ^ 2 - s ^ 2) * (X - v) + 2 * c * s * Z, -(2 * c * s) * Y]

private theorem bend_pauli (hc : c ^ 2 + s ^ 2 = 1)
    (e : 2 * c * s * (X - v) + (c ^ 2 - s ^ 2) * Z = r) :
    let A := bendField m f g c s X Y Z u v
    (X - v) * s + Z * c - A 2 * s = r * c ∧ (X - v) * c - Z * s + A 2 * c = r * s ∧
    -Y * s - A 1 * s - A 3 * c = 0 ∧ Y * c - A 1 * c + A 3 * s = 0 := by
  change (X - v) * s + Z * c - (-(c ^ 2 - s ^ 2) * (X - v) + 2 * c * s * Z) * s = r * c ∧
    (X - v) * c - Z * s + (-(c ^ 2 - s ^ 2) * (X - v) + 2 * c * s * Z) * c = r * s ∧
    -Y * s - (c ^ 2 - s ^ 2) * Y * s - -(2 * c * s) * Y * c = 0 ∧
    Y * c - (c ^ 2 - s ^ 2) * Y * c + -(2 * c * s) * Y * s = 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination c * e - (s * (X - v) + c * Z) * hc
  · linear_combination s * e - (c * (X - v) - s * Z) * hc
  · linear_combination Y * s * hc
  · linear_combination -Y * c * hc

set_option maxHeartbeats 1200000 in
-- Eight real component equations use the same four local Pauli identities.
private theorem bend_action_raw {A : Spacetime}
    (a : (X - v) * s + Z * c - A 2 * s = r * c) (b : (X - v) * c - Z * s + A 2 * c = r * s)
    (p : -Y * s - A 1 * s - A 3 * c = 0) (q : Y * c - A 1 * c + A 3 * s = 0)
    (w : g * r + f * u = (m + A 0) * f) (l : -f * r + g * u = (A 0 - m) * g) (es : u * s = 0) :
    ∑ i, (currentMatrix i).mulVec (Complex.I • bendDerivative f g c s X Y Z u v i) =
      columnSource m A (bendColumn f g c s) := by
  rw [columnSource_expand]
  change _ = m • CorrelationCircle.B.mulVec (bendColumn f g c s) +
    ∑ i, (η i * A i) • (currentMatrix i).mulVec (bendColumn f g c s)
  funext i
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
  fin_cases i <;> apply Complex.ext <;>
    simp [current_entries, CorrelationCircle.A, CorrelationCircle.B, standardCoeffs, η,
      bendColumn, bendDerivative, basis, Complex.real_smul, Complex.mul_im, Complex.mul_re]
  · linear_combination g * a + c * w
  · linear_combination g * p
  · linear_combination g * b + s * w - 2 * f * es
  · linear_combination g * q
  · linear_combination f * p
  · linear_combination -f * a + c * l
  · linear_combination f * q
  · linear_combination -f * b + s * l - 2 * g * es

/-- Sufficient conditions at a single event. The spin may tilt
where the chiral angle is locally constant. -/
theorem bend_action (hm : f ^ 2 + g ^ 2 = 1) (hc : c ^ 2 + s ^ 2 = 1)
    (e : 2 * c * s * (X - v) + (c ^ 2 - s ^ 2) * Z = m * (2 * f * g)) (es : u * s = 0) :
    ∑ i, (currentMatrix i).mulVec (Complex.I • bendDerivative f g c s X Y Z u v i) =
      columnSource m (bendField m f g c s X Y Z u v) (bendColumn f g c s) := by
  obtain ⟨a,b,p,q⟩ := bend_pauli (m := m) (f := f) (g := g) (u := u) hc e
  refine bend_action_raw a b p q ?_ ?_ es
  · simp only [bendField, Matrix.cons_val_zero]
    linear_combination m * f * hm
  simp only [bendField, Matrix.cons_val_zero]
  linear_combination -m * g * hm

end Zitter.SelfField
