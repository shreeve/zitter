/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BubbleRadius
import Zitter.ElectronDispersion

/-!
# Two polarizations at a finite centered cutoff

Here the parameter v multiplies the second propagator denominator,
so the original loop momentum is shifted by v q. The unwanted surface
term and the transverse part are kept separate.
-/

noncomputable section
namespace Zitter.Polarization
open MeasureTheory Vertex Metric Set MassScale
open scoped RealInnerProductSpace

variable {C : Fin 4 → SpinMatrix 4} {m d R v : ℝ}

def transverse (a b q : FourSpace) := ‖q‖^2 * ⟪a,b⟫ - ⟪a,q⟫ * ⟪b,q⟫

def shiftMass (d : ℝ) (q : FourSpace) (v : ℝ) := d + vpPair v * ‖q‖^2

theorem shift_pos (hd : 0 < d) (q : FourSpace) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < shiftMass d q v :=
  add_pos_of_pos_of_nonneg hd (mul_nonneg (vpPair_range hv).1 (sq_nonneg _))

def oddPart (a b q : FourSpace) (v : ℝ) :=
  (4*(2*v-1)) • (⟪a,b⟫ • q - ⟪b,q⟫ • a - ⟪a,q⟫ • b)

def traceRemainder (a b c l : FourSpace) :=
  ⟪l,c⟫ + (2 * ‖l‖^2 * ⟪a,b⟫ - 8 * ⟪l,a⟫ * ⟪l,b⟫)

private theorem cancel (R : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (a b c : FourSpace) :
    (∫ l in ball (0 : FourSpace) R, f ‖l‖ * traceRemainder a b c l) = 0 := by
  let B := fun i j : Fin 4 => (if i = j then 2*⟪a,b⟫ else 0) - 8*a i*b j
  have t : (∑ i, B i i) = 0 := by
    simp only [B, ite_true, Fin.sum_univ_four, PiLp.inner_apply, Real.inner_apply]
    ring
  have e (l : FourSpace) : traceRemainder a b c l =
      0 + (∑ i, l i*c i) + ∑ i, ∑ j, (l i*l j) * B i j := by
    simp only [traceRemainder, B, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_four]
    norm_num
    ring
  simp_rw [e]
  rw [radial_quadratic R hf _ _ B t, mul_zero]

theorem translated_trace (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 ≤ d)
    (a b q : FourSpace) (v : ℝ) (l : FourSpace) :
    bubbleTrace (gammaOf C) d a b (l + v • q) (l + v • q - q) =
      (4*shiftMass d q v + 2*‖l‖^2) * ⟪a,b⟫ -
        8*vpPair v * transverse a b q + traceRemainder a b (oddPart a b q v) l := by
  rw [bubble_trace h hm hd]
  simp only [traceRemainder, oddPart, transverse, shiftMass, vpPair, inner_sub_right,
    inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm l a, real_inner_comm l b, real_inner_comm l q]
  ring

/-- Translated integrand with the two denominators combined. -/
def parameter (G : Fin 4 → SpinMatrix 4) (d : ℝ) (a b q : FourSpace) (v : ℝ)
    (l : FourSpace) :=
  1/(‖l‖^2 + shiftMass d q v)^2 * bubbleTrace G d a b (l + v • q) (l + v • q - q)

private theorem finite_int {f : FourSpace → ℝ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (ball 0 R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ R)).mono_set
    ball_subset_closedBall

/-- Exact separation on a finite four-ball. -/
theorem finite_bubble (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d)
    (a b q : FourSpace) (hv : v ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ R) :
    (∫ l in ball (0 : FourSpace) R, parameter (gammaOf C) d a b q v l) =
      surface R (shiftMass d q v) * ⟪a,b⟫ -
        8*vpPair v * transverse a b q * logBlock R (shiftMass d q v) := by
  let D := shiftMass d q v
  let F := fun r : ℝ => 1 / (r^2+D)^2
  have p : 0 < D := shift_pos hd q hv
  have c : Continuous F := by unfold F; fun_prop (disch := intro; positivity)
  let u := fun l : FourSpace => F ‖l‖ * (4*D + 2*‖l‖^2) * ⟪a,b⟫
  let t := fun l : FourSpace => 8*vpPair v * transverse a b q * F ‖l‖
  let r := fun l : FourSpace => F ‖l‖ * traceRemainder a b (oddPart a b q v) l
  have i := finite_int (f := u) (by unfold u; fun_prop) R
  have j := finite_int (f := t) (by unfold t; fun_prop) R
  have k := finite_int (f := r) (by unfold r traceRemainder; fun_prop) R
  have e (l : FourSpace) : parameter (gammaOf C) d a b q v l = u l - t l + r l := by
    rw [parameter, translated_trace h hm hd.le]
    unfold u t r F D
    ring
  simp_rw [e]
  rw [integral_add (f := fun l => u l - t l) (i.sub j) k, integral_sub i j]
  unfold u t r
  rw [cancel R c, add_zero, integral_mul_const, integral_const_mul]
  unfold F
  rw [radial_surface p hR,
    radial_log p hR]

end Zitter.Polarization
