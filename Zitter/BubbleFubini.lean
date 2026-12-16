/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BubbleGrowth

/-!
# Feynman parametrization of the original Euclidean fermion loop

The two standard electron propagators are combined pointwise. Subtract
the regulators before the unbounded momentum integral. Absolute
convergence permits Fubini and a parameter-dependent translation.
-/

noncomputable section
namespace Zitter.Polarization
open Vertex Set Real MeasureTheory Filter MassScale
open scoped RealInnerProductSpace

variable {C : Fin 4 → SpinMatrix 4} {m d U : ℝ}

/-- Original Euclidean two-propagator integrand. -/
def bare (G : Fin 4 → SpinMatrix 4) (d : ℝ) (a b q l : FourSpace) :=
  bubbleTrace G d a b l (l-q) / ((‖l‖^2+d)*(‖l-q‖^2+d))

def regulatedBubble (G : Fin 4 → SpinMatrix 4) (d U : ℝ) (a b q l : FourSpace) :=
  twice (fun D => bare G D a b q l) d U

private theorem two_poles {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ v : ℝ in Ioo 0 1, 1 / ((1-v)*a + v*b)^2) = 1/(a*b) := by
  have p (v : ℝ) (hv : v ∈ Icc 0 1) : 0 < (1-v)*a + v*b := by
    rcases eq_or_lt_of_le hv.1 with h|h
    · subst v
      simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv.2) ha.le) (mul_pos h hb)
  have u : Continuous (fun v : ℝ => ((1-v)*a + v*b)^2) := by fun_prop
  have c : ContinuousOn (fun v : ℝ => 1/((1-v)*a + v*b)^2) (Icc 0 1) :=
    (continuousOn_const (c := (1 : ℝ))).div u.continuousOn (fun v hv => pow_ne_zero _ (p v hv).ne')
  have e (v : ℝ) (hv : v ∈ uIcc 0 1) : HasDerivAt (fun x => x/((1-x)*a+x*b)/a)
      (1 / ((1-v)*a+v*b)^2) v := by
    rw [uIcc_of_le zero_le_one] at hv
    have h := hasDerivAt_id' v
    have j := p v hv
    apply ((h.div (((h.const_sub 1).mul_const a).add (h.mul_const b)) j.ne').div_const a)
      |>.congr_deriv
    simp only [Pi.add_apply]
    field_simp
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt e (c.intervalIntegrable_of_Icc zero_le_one)]
  simp [div_eq_mul_inv, mul_comm]

private theorem complete_square (d v : ℝ) (q l : FourSpace) :
    ‖l - v • q‖^2 + shiftMass d q v = (1-v)*(‖l‖^2+d) + v*(‖l-q‖^2+d) := by
  simp only [shiftMass, vpPair, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem formula (G : Fin 4 → SpinMatrix 4) (hd : 0 < d) (a b q l : FourSpace) :
    IntegrableOn (fun v => parameter G d a b q v (l - v • q)) (Ioo 0 1) ∧
    (∫ v : ℝ in Ioo 0 1, parameter G d a b q v (l - v • q)) = bare G d a b q l := by
  simp only [parameter, sub_add_cancel]
  constructor
  · have h : ContinuousOn (fun v : ℝ =>
        1 / (‖l-v • q‖^2+shiftMass d q v)^2 * bubbleTrace G d a b l (l-q)) (Icc 0 1) := by
      have u : Continuous (fun v : ℝ => (‖l-v • q‖^2+shiftMass d q v)^2) := by
        unfold shiftMass vpPair
        fun_prop
      have t (v : ℝ) (hv : v ∈ Icc 0 1) : (‖l-v • q‖^2+shiftMass d q v)^2 ≠ 0 :=
        pow_ne_zero _ (add_pos_of_nonneg_of_pos (sq_nonneg _) (shift_pos hd q hv)).ne'
      exact ((continuousOn_const (c := (1 : ℝ))).div u.continuousOn t).mul continuousOn_const
    exact (h.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · simp_rw [complete_square]
    rw [integral_mul_const, two_poles (by positivity) (by positivity), bare]
    ring

theorem regulated_formula (G : Fin 4 → SpinMatrix 4) (hd : 0 < d) (hU : 0 ≤ U)
    (a b q l : FourSpace) :
    regulatedBubble G d U a b q l =
      ∫ v : ℝ in Ioo 0 1, centered G d U a b q v (l - v • q) := by
  obtain ⟨i,x⟩ := formula G hd a b q l
  obtain ⟨j,y⟩ := formula G (show 0 < d+U by positivity) a b q l
  obtain ⟨k,z⟩ := formula G (show 0 < d+2*U by positivity) a b q l
  simp only [regulatedBubble, centered, twice]
  rw [integral_add (f := fun v => parameter G d a b q v (l - v • q) -
      2 * parameter G (d+U) a b q v (l - v • q)) (Integrable.sub i (j.const_mul 2)) k,
    integral_sub i (j.const_mul 2), integral_const_mul, x, y, z]

private theorem shifted_int (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (a b q : FourSpace) :
    Integrable (Function.uncurry (fun v l => centered (gammaOf C) d U a b q v (l - v • q)))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  obtain ⟨f,i,e⟩ := centered_bound h hm hd hU a b q
  let g := fun v l => centered (gammaOf C) d U a b q v (l - v • q)
  have j : StronglyMeasurable (Function.uncurry g) :=
    ((centered_meas h hm hd hU a b q).comp
      (show Measurable (fun x : ℝ × FourSpace => (x.1, x.2 - x.1 • q)) by fun_prop))
        |>.stronglyMeasurable
  have r (v : ℝ) (hv : v ∈ Ioo 0 1) : Integrable (g v) :=
    (centered_int h hm hd hU a b q (Ioo_subset_Icc_self hv)).comp_sub_right _
  refine (integrable_prod_iff j.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact r v hv
  · have k : StronglyMeasurable (Function.uncurry (fun v l => ‖g v l‖)) := j.norm
    refine (integrableOn_const (C := ∫ l, f l) (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)).mono'
      k.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine (integral_mono (r v hv).norm (i.comp_sub_right (v • q))
      (fun l => e v (Ioo_subset_Icc_self hv) (l-v • q))).trans_eq ?_
    exact integral_sub_right_eq_self _ _

/-- The regulated two-propagator amplitude is absolutely convergent
before translation and equals the centered parameter integral. -/
theorem bubble_fubini (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (a b q : FourSpace) :
    Integrable (regulatedBubble (gammaOf C) d U a b q) ∧
    (∫ l, regulatedBubble (gammaOf C) d U a b q l) =
      ∫ v : ℝ in Ioo 0 1, ∫ l, centered (gammaOf C) d U a b q v l := by
  have i := shifted_int h hm hd hU a b q
  rw [funext (regulated_formula (gammaOf C) hd hU a b q)]
  refine ⟨i.integral_prod_right, (integral_integral_swap i).symm.trans ?_⟩
  exact integral_congr_ae (Eventually.of_forall fun v => integral_sub_right_eq_self
    (centered (gammaOf C) d U a b q v) (v • q))

end Zitter.Polarization
