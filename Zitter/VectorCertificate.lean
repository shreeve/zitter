/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VectorPolynomial

/-!
# A rational certificate for the least magnetic response

At any r with D > 0, the exact remainder after replacing 1/D by
2p - Dp² is (1-Dp)²/D. For a fixed polynomial p the lower integral
is affine in z. Two evaluations suffice for a uniform lower bound.
At one interior z we bound the remainder from above using D ≥ 1/4.
The polynomial was selected numerically. Only rational arithmetic
enters the checks below.
-/

noncomputable section
namespace Zitter.VectorMoment
open Set Real MeasureTheory Filter Topology

variable {s z r : ℝ}
open Zitter.VectorMoment.Poly

namespace Certificate

/-- Common polynomial for the entire mass range, in increasing powers of r. -/
def trial : Coeff :=
  ([33866447781255, 35058687411734, -48823260879405, 53126716132340,
    -681404088123708, 1749809057757185, -1938589198002150,
    1034351258054046, -219457806643090] : Coeff).map ((1/10^13 : ℚ) * ·)

def light : Coeff := [0,0,1]
def heavy : Coeff := [2/3,-2/3]
def weight : Coeff := [0,0,2,-2]
def testPoint : ℚ := 44257819 / 100000000
def sample : Coeff := plus (light.map ((1-testPoint) * ·)) (heavy.map (testPoint * ·))

def lower (d : Coeff) : Coeff :=
  times weight (times trial (plus [2] (times [-1] (times d trial))))

def upper : Coeff :=
  let err := plus [1] (times [-1] (times sample trial))
  plus (lower sample) (times [4] (times weight (times err err)))

theorem light_check : (5096691413 / 10^10 : ℚ) < area (lower light) 0 := by decide +kernel
theorem heavy_check : (5096691413 / 10^10 : ℚ) < area (lower heavy) 0 := by decide +kernel
theorem upper_check : area upper 0 < (5096691414 / 10^10 : ℚ) := by decide +kernel

theorem light_eval (r : ℝ) : value light r = r^2 := by
  simp [light, value, sq]

theorem heavy_eval (r : ℝ) : value heavy r = 2/3*(1-r) := by
  norm_num [heavy, value]
  ring

theorem weight_eval (r : ℝ) : value weight r = 2*r^2*(1-r) := by
  norm_num [weight, value]
  ring

theorem sample_eval (r : ℝ) : value sample r = mixDen testPoint r := by
  rw [sample, value_plus, value_map, value_map, light_eval, heavy_eval, Rat.cast_sub, Rat.cast_one]
  unfold mixDen
  ring

theorem lower_eval (d : Coeff) (r : ℝ) :
    value (lower d) r = 2*r^2*(1-r)*(2*value trial r - value d r * (value trial r)^2) := by
  simp only [lower, value_times, value_plus, weight_eval]
  norm_num only [value]
  ring

theorem upper_eval (r : ℝ) :
    value upper r = value (lower sample) r +
      4 * (2*r^2*(1-r)) * (1 - mixDen testPoint r * value trial r)^2 := by
  simp only [upper, value_plus, value_times, sample_eval, weight_eval]
  norm_num only [value]
  ring

end Certificate
end Zitter.VectorMoment
