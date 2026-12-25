/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPole

/-!
# The three-dimensional spinor and its first derivatives
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

theorem raise_linear (u v : Column) (a b : ℝ) :
    raiseX (a • u + Complex.I • b • v) =
      a • raiseX u + Complex.I • b • raiseX v := by
  simp only [raiseX,Matrix.mulVec_add,Matrix.mulVec_smul,smul_add]
  simp only [smul_comm Complex.I (_ : ℝ)]
  abel

theorem slash_linear (x : Position) (u v : Column) (a b : ℝ) :
    slash x (a • u + Complex.I • b • v) =
      a • slash x u + Complex.I • b • slash x v := by
  simp only [slash,Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,Finset.sum_add_distrib,
    Finset.smul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => smul_comm _ _ _))
    (Finset.sum_congr rfl (fun i _ => by rw [smul_comm (x i) Complex.I,smul_comm (x i) b]))

theorem winding_action (l : ℕ) (flip : Bool) (hx : 0 < ‖x‖) (a b : ℝ) :
    let u := pole flip
    (-Complex.I) • (∑ i, (A i).mulVec
      (windingJet l x i • (a • u + Complex.I • b • slash x u))) =
      winding l x • (((l : ℝ) * b) • u +
        ((l : ℝ) * a / ‖x‖ ^ 2) • (Complex.I • slash x u)) := by
  intro u
  rw [winding_sum,raise_linear,slash_linear,slash_square,raise_pole,raise_slash,smul_zero,
    zero_add]
  have n : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h := winding_product l x
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast]
  linear_combination (norm := (field_simp; ring_nf; simp [Complex.I_sq]; ring))
    2 * (b : ℂ) * pole flip i * h

/-- A stretched wave in Cartesian coordinates. For the negative-index
branch flip = false. To get the positive branch use flip = true with
radial arguments Q and -P. -/
def stretched (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) (x : Position) : Column :=
  winding l x • spinor P Q (pole flip) x

def stretchedJet (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ)
    (x : Position) (p q : ℝ) (i : Fin 3) : Column :=
  windingJet l x i • spinor P Q (pole flip) x + winding l x • jet P Q (pole flip) x p q i

theorem stretched_deriv (l : ℕ) (flip : Bool) (hx : 0 < ‖x‖)
    (hp : HasDerivAt P p ‖x‖) (hq : HasDerivAt Q q ‖x‖) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => stretched l flip P Q (x + t • axis i))
      (stretchedJet l flip P Q x p q i) 0 := by
  have j := (winding_deriv l hx i).fun_smul (jet_deriv hx (pole flip) hp hq i)
  simp only [zero_smul, add_zero] at j
  rw [stretchedJet,add_comm]
  exact j

end Zitter.BoundElectron
