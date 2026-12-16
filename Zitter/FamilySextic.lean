/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LeptonWindow
import Zitter.SexticSelection

/-!
# The ordinary monomial coefficients of a symmetric homogeneous sextic

There are seven exponent patterns of weight six in three variables.
Use the coefficient of each distinct monomial, without multinomial
weights. We strip off any common positive factor. The price of a
particular shape will be expressed in this explicit integer basis.
-/

noncomputable section
namespace Zitter.Spectroscopy

/-- The seven orbit sums in order 600, 510, 420, 411, 330, 321, 222.
Each monomial occurs exactly once. -/
def familySextic (a b c d e f g : ℤ) (x y z : ℝ) : ℝ :=
  a * (x ^ 6 + y ^ 6 + z ^ 6) +
  b * (x ^ 5 * (y + z) + y ^ 5 * (z + x) + z ^ 5 * (x + y)) +
  c * (x ^ 4 * (y ^ 2 + z ^ 2) + y ^ 4 * (z ^ 2 + x ^ 2) + z ^ 4 * (x ^ 2 + y ^ 2)) +
  d * (x * y * z) * (x ^ 3 + y ^ 3 + z ^ 3) +
  e * ((x * y) ^ 3 + (y * z) ^ 3 + (z * x) ^ 3) +
  f * (x * y * z) * (x ^ 2 * (y + z) + y ^ 2 * (z + x) + z ^ 2 * (x + y)) +
  g * (x * y * z) ^ 2

/-- The cyclic and transposition invariances. -/
theorem family_symmetric (a b c d e f g : ℤ) (x y z : ℝ) :
    familySextic a b c d e f g x y z = familySextic a b c d e f g y z x ∧
    familySextic a b c d e f g x y z = familySextic a b c d e f g y x z := by
  unfold familySextic
  constructor <;> ring

/-- Expansion into the elementary symmetric functions without any restriction
on the spread. -/
theorem family_elementary (a b c d e f g : ℤ) (x y z : ℝ) :
    let s := x + y + z
    let p := x * y + y * z + z * x
    let r := x * y * z
    familySextic a b c d e f g x y z =
      a * (s ^ 6 - 6 * s ^ 4 * p + 9 * s ^ 2 * p ^ 2 - 2 * p ^ 3 +
        6 * s ^ 3 * r - 12 * s * p * r + 3 * r ^ 2) +
      b * (s ^ 4 * p - 4 * s ^ 2 * p ^ 2 + 2 * p ^ 3 - s ^ 3 * r + 7 * s * p * r - 3 * r ^ 2) +
      c * (s ^ 2 * p ^ 2 - 2 * p ^ 3 - 2 * s ^ 3 * r + 4 * s * p * r - 3 * r ^ 2) +
      d * (s ^ 3 * r - 3 * s * p * r + 3 * r ^ 2) +
      e * (p ^ 3 - 3 * s * p * r + 3 * r ^ 2) + f * (s * p * r - 3 * r ^ 2) + g * r ^ 2 := by
  unfold familySextic
  dsimp only
  ring

/-- If six times the pair sum equals the square of the sum, only a
quadratic function of the product remains at fixed sum. The numerical
factor 216 clears all denominators. -/
theorem family_quadratic (a b c d e f g : ℤ) (x y z s : ℝ)
    (hs : x + y + z = s) (hp : 6 * (x * y + y * z + z * x) = s ^ 2) :
    216 * familySextic a b c d e f g x y z =
      ((52 * a + 14 * b + 4 * c + e : ℤ) : ℝ) * s ^ 6 +
      36 * ((24 * a + b - 8 * c + 3 * d - 3 * e + f : ℤ) : ℝ) * s ^ 3 * (x * y * z) +
      216 * ((3 * a - 3 * b - 3 * c + 3 * d + 3 * e - 3 * f + g : ℤ) : ℝ) * (x * y * z) ^ 2 := by
  have h : x * y + y * z + z * x = s ^ 2 / 6 := by linarith
  rw [family_elementary, hs, h]
  push_cast
  ring

end Zitter.Spectroscopy
