/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.NullHelix

/-!
# The Hopf chart on a circular light-speed test path

For positive angular rate ω the test circle has radius 1/ω.
The chart coordinate is a real constant times the inverse
phase. It is zero exactly when the test radius is one.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

open Polynomial
variable {p p' : Polynomial ℂ}

variable {ω s b : ℝ} {n : ℕ}

/-- Complex rotation of angular speed ω. -/
def helixPhase (ω t : ℝ) : ℂ := Complex.exp (↑(ω*t) * Complex.I)

/-- Initial chart coordinate on the test circle at unit field length.
Only used with nonzero frequency in geometric statements. -/
def ringRatio (ω : ℝ) := (ω^2 - 1)/(2*ω)

theorem helixPhase_norm (ω s : ℝ) : ‖helixPhase ω s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem helixPhase_ne (ω s : ℝ) : helixPhase ω s ≠ 0 := Complex.exp_ne_zero _

theorem helixPhase_add (ω r s : ℝ) :
    helixPhase ω (r+s) = helixPhase ω r * helixPhase ω s := by
  rw [helixPhase, helixPhase, helixPhase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem helixPhase_neg (ω s : ℝ) : helixPhase (-ω) s = (helixPhase ω s)⁻¹ := by
  rw [helixPhase, helixPhase, neg_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

theorem helixPhase_zero (ω : ℝ) : helixPhase ω 0 = 1 := by simp [helixPhase]

theorem helixPhase_pow (n : ℕ) (ω s : ℝ) :
    helixPhase ω s ^ n = helixPhase (n*ω) s := by
  rw [helixPhase, helixPhase, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem helixPhase_period (h : ω ≠ 0) (s : ℝ) :
    helixPhase ω (s + 2*π/ω) = helixPhase ω s := by
  rw [helixPhase_add, helixPhase, helixPhase, mul_div_cancel₀ _ h, Complex.ofReal_mul 2 π,
    Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]

theorem ringRatio_zero_iff (h : 0 < ω) : ringRatio ω = 0 ↔ ω = 1 := by
  rw [ringRatio, div_eq_zero_iff, or_iff_left (by positivity : 2*ω ≠ 0), sub_eq_zero]
  constructor <;> intro c <;> nlinarith

theorem ringRatio_examples :
    ringRatio 1 = 0 ∧ ringRatio 2 = 3/4 ∧ helixPhase 0 π = 1 ∧ helixPhase 1 π = -1 := by
  norm_num [ringRatio, helixPhase, Complex.exp_pi_mul_I]

theorem zitter_lossDen (h : ω ≠ 0) (s : ℝ) :
    lossDen (zitterPos ω s) = (ω^2+1)/ω^2 := by
  simp [lossDen,zitterPos]
  field_simp
  linear_combination sin_sq_add_cos_sq (ω*s)

theorem zitter_hopfU (h : ω ≠ 0) (s : ℝ) :
    hopfU (zitterPos ω s) = ↑(2*ω/(ω^2+1) : ℝ) * helixPhase ω s := by
  have d : 0 < ω^2+1 := by positivity
  rw [hopfU, zitter_lossDen h]
  apply Complex.ext <;>
    simp only [helixPhase, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
    norm_num [zitterPos] <;> field_simp

theorem zitter_hopfV (h : ω ≠ 0) (s : ℝ) :
    hopfV (zitterPos ω s) = ↑((ω^2-1)/(ω^2+1) : ℝ) := by
  have d : 0 < ω^2+1 := by positivity
  rw [hopfV, zitter_lossDen h]
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;> norm_num [zitterPos]
  field_simp
  ring

theorem zitter_off_axis (h : ω ≠ 0) (s : ℝ) : hopfU (zitterPos ω s) ≠ 0 := by
  rw [zitter_hopfU h]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (mul_ne_zero two_ne_zero h) (by positivity))) (helixPhase_ne _ _)

theorem zitter_hopfRatio (h : ω ≠ 0) (s : ℝ) :
    hopfRatio (zitterPos ω s) = ↑(ringRatio ω) * helixPhase (-ω) s := by
  have a : (ω^2-1)/(ω^2+1) / (2*ω/(ω^2+1)) = ringRatio ω := by
    have p : 0 < ω^2+1 := by positivity
    unfold ringRatio
    field_simp
  rw [hopfRatio, zitter_hopfU h, zitter_hopfV h, div_mul_eq_div_div, ← Complex.ofReal_div,
    a, helixPhase_neg, div_eq_mul_inv]

end Zitter.SelfField
