/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaResult

/-!
# Comparing two charges after removing the ordinary atomic scaling
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}

variable {S : ℝ → ℝ}


/-- A fixed screening shape as a function of radius divided by length. -/
def scaledField (S : ℝ → ℝ) (z d r : ℝ) := -z * S (r / d) / r

/-- We will rule out simultaneous thresholds at the same radial
label whenever the scaled length at the larger charge is no shorter. -/
structure Dilation (S : ℝ → ℝ) (k u v a b : ℝ) (F G : ℝ → ℝ) : Prop where
  pos : 0 < u
  rise : u < v
  left_pos : 0 < a
  right_pos : 0 < b
  longer : u * a ≤ v * b
  shape : ∀ x, 0 < x → S x ∈ Icc (0 : ℝ) 1
  core : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < S x
  first : Shot k 1 (scaledField S u a) F
  second : Shot k 1 (scaledField S v b) G

def skew (k u v a b : ℝ) (F G : ℝ → ℝ) (x : ℝ) :=
  u * large k F (a * x) * small k G (b * x) -
  v * large k G (b * x) * small k F (a * x)

def gain (S : ℝ → ℝ) (u v a b x : ℝ) :=
  (v ^ 2 - u ^ 2) * S x / x + 2 * (v * b - u * a)

def scaleGap (a b : ℝ) (F G : ℝ → ℝ) (x : ℝ) := F (a * x) - G (b * x)

theorem Dilation.gain_bounds (h : Dilation S k u v a b F G) (hx : 0 < x) :
    0 ≤ gain S u v a b x ∧ gain S u v a b x ≤ (v ^ 2 - u ^ 2) / x + 2 * (v * b - u * a) := by
  have p := sub_pos.mpr (pow_lt_pow_left₀ h.rise h.pos.le (by decide : 2 ≠ 0))
  refine ⟨add_nonneg (div_nonneg (mul_nonneg p.le (h.shape _ hx).1) hx.le)
    (mul_nonneg two_pos.le (sub_nonneg.mpr h.longer)),?_⟩
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right p.le (h.shape _ hx).2) hx.le) _

theorem Dilation.live (h : Dilation S k u v a b F G) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < gain S u v a b x :=
  add_pos_of_pos_of_nonneg (div_pos (mul_pos
    (sub_pos.mpr (pow_lt_pow_left₀ h.rise h.pos.le (by decide : 2 ≠ 0))) (h.core x hx)) hx.1)
    (mul_nonneg two_pos.le (sub_nonneg.mpr h.longer))

theorem Dilation.gap_step (h : Dilation S k u v a b F G) (hx : 0 < x) :
    HasDerivAt (scaleGap a b F G)
      (phaseField k 1 (scaledField S u a) (a * x) (F (a * x)) * a -
       phaseField k 1 (scaledField S v b) (b * x) (G (b * x)) * b) x := by
  have i := (h.first.step _ (mul_pos h.left_pos hx)).comp x ((hasDerivAt_id' x).const_mul a)
  have j := (h.second.step _ (mul_pos h.right_pos hx)).comp x ((hasDerivAt_id' x).const_mul b)
  simpa only [mul_one] using! i.sub j

end Zitter.BoundElectron.Parity
