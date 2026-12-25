/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySmall

/-!
# Comparison at a common energy, without imposing a second far boundary
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


/-- F is the positive-index phase. G is the negative-index phase
at the very same energy. It need not define a bound state. -/
structure Pair (k e : ℝ) (V F G : ℝ → ℝ) : Prop where
  pos : 0 < k
  plus : Shot k e V F
  minus : Shot (-k) e V G

abbrev overlap (k : ℝ) (F G : ℝ → ℝ) :=
  dot (large (-k) G) (small (-k) G) (large k F) (small k F)
abbrev wedge (k : ℝ) (F G : ℝ → ℝ) :=
  area (large (-k) G) (small (-k) G) (large k F) (small k F)
abbrev response (k : ℝ) (F G : ℝ → ℝ) :=
  weight k (large (-k) G) (small (-k) G) (large k F) (small k F)
abbrev freePart (k e : ℝ) (V F G : ℝ → ℝ) :=
  base e V (large (-k) G) (small (-k) G) (large k F) (small k F)
abbrev flux (k e : ℝ) (V Z F G : ℝ → ℝ) :=
  current k e V Z (large (-k) G) (small (-k) G) (large k F) (small k F)

def product (k : ℝ) (F G : ℝ → ℝ) (r : ℝ) :=
  exp (logLength (-k) G r) * exp (logLength k F r)

theorem product_pos (k : ℝ) (F G : ℝ → ℝ) (r : ℝ) : 0 < product k F G r :=
  mul_pos (exp_pos _) (exp_pos _)

theorem overlap_eq (k : ℝ) (F G : ℝ → ℝ) (r : ℝ) :
    overlap k F G r = product k F G r * cos (G r - F r) := by
  rw [overlap,polar_dot,← neg_sub (G r) (F r),cos_neg]
  rfl

theorem wedge_eq (k : ℝ) (F G : ℝ → ℝ) (r : ℝ) :
    wedge k F G r = -product k F G r * sin (G r - F r) := by
  rw [wedge,polar_area,← neg_sub (G r) (F r),sin_neg,mul_neg,neg_mul]
  rfl

theorem Pair.overlap_step (h : Pair k e V F G) (hr : 0 < r) :
    HasDerivAt (overlap k F G) (-2 * (product k F G r * sin (G r + F r))) r := by
  refine (dot_slope h.minus.channel h.plus.channel hr).congr_deriv ?_
  unfold product large small
  rw [sin_add]
  ring

theorem Pair.step (h : Pair k e V F G) (hr : 0 < r) :
    HasDerivAt (response k F G) (-overlap k F G r / r ^ 2) r :=
  weight_slope h.minus.channel h.plus.channel h.pos hr

theorem Pair.fix (h : Pair k e V F G) (v : Electric z V Z) (hr : 0 < r) :
    HasDerivWithinAt (fun x => freePart k e V F G x + response k F G x * Z r)
      0 (Ici r) r := frozen h.minus.channel h.plus.channel h.pos hr (v.gauss _ hr)

end Zitter.BoundElectron.Parity
