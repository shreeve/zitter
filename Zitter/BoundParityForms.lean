/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMonotoneFactor

/-!
# Bilinear forms for the two parities at a common energy
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

/-- X=(A,D) has negative index and Y=(P,Q) positive index.
Dot product, oriented area, and the weighted sum which records the
response of the Coulomb symmetry to a change in enclosed charge. -/
def dot (A D P Q : ℝ → ℝ) (r : ℝ) := A r * P r + D r * Q r

def area (A D P Q : ℝ → ℝ) (r : ℝ) := A r * Q r - D r * P r

def weight (k : ℝ) (A D P Q : ℝ → ℝ) (r : ℝ) :=
  area A D P Q r / k + dot A D P Q r / r

def base (e : ℝ) (V A D P Q : ℝ → ℝ) (r : ℝ) :=
  A r * P r - D r * Q r - (e - V r) * dot A D P Q r

def current (k e : ℝ) (V Z A D P Q : ℝ → ℝ) (r : ℝ) :=
  base e V A D P Q r + weight k A D P Q r * Z r

theorem dot_slope (f : Channel (-k) 1 e V A D) (g : Channel k 1 e V P Q) (hr : 0 < r) :
    HasDerivAt (dot A D P Q) (-2 * (A r * Q r + D r * P r)) r := by
  refine (((f.upper r hr).mul (g.upper r hr)).add
    ((f.lower r hr).mul (g.lower r hr))).congr_deriv ?_
  ring

theorem area_slope (f : Channel (-k) 1 e V A D) (g : Channel k 1 e V P Q) (hr : 0 < r) :
    HasDerivAt (area A D P Q) (2 * k * (A r * Q r + D r * P r) / r) r := by
  refine (((f.upper r hr).mul (g.lower r hr)).sub
    ((f.lower r hr).mul (g.upper r hr))).congr_deriv ?_
  ring

theorem weight_slope (f : Channel (-k) 1 e V A D) (g : Channel k 1 e V P Q)
    (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (weight k A D P Q) (-(dot A D P Q r) / r ^ 2) r := by
  refine (((area_slope f g hr).div_const k).add
    ((dot_slope f g hr).div (hasDerivAt_id' r) hr.ne')).congr_deriv ?_
  field_simp
  ring

theorem base_slope (f : Channel (-k) 1 e V A D) (g : Channel k 1 e V P Q)
    (hr : 0 < r) (v : HasDerivWithinAt V (z / r ^ 2) (Ici r) r) :
    HasDerivWithinAt (base e V A D P Q) (z * dot A D P Q r / r ^ 2) (Ici r) r := by
  have i := ((f.upper r hr).mul (g.upper r hr)).sub ((f.lower r hr).mul (g.lower r hr))
  refine (i.hasDerivWithinAt.sub
    ((v.const_sub e).mul (dot_slope f g hr).hasDerivWithinAt)).congr_deriv ?_
  ring

/-- The local Coulomb intertwining identity. Freeze the enclosed
charge z at the observation radius and the two derivatives cancel. -/
theorem frozen (f : Channel (-k) 1 e V A D) (g : Channel k 1 e V P Q)
    (hk : 0 < k) (hr : 0 < r) (v : HasDerivWithinAt V (z / r ^ 2) (Ici r) r) :
    HasDerivWithinAt (fun x => base e V A D P Q x + weight k A D P Q x * z) 0 (Ici r) r := by
  refine ((base_slope f g hr v).add
    (((weight_slope f g hk hr).mul_const z).hasDerivWithinAt)).congr_deriv ?_
  ring

end Zitter.BoundElectron.Parity
