/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BubbleDifference
import Zitter.PauliVillars

/-!
# Absolute convergence of the doubly subtracted bubble

At fixed parameters the numerator splits into the denominator times
a constant and a homogeneous polynomial of degree two independent of
the fermion mass. Bound the latter on a compact rescaled domain.
-/

noncomputable section
namespace Zitter.Polarization
open MeasureTheory Vertex Real Metric Set MassScale
open scoped RealInnerProductSpace

variable {C : Fin 4 → SpinMatrix 4} {m d U v : ℝ}

private def core (a b q : FourSpace) (v : ℝ) (l : FourSpace) :=
  ⟪l,oddPart a b q v⟫ - 8*⟪l,a⟫*⟪l,b⟫ - 8*vpPair v*transverse a b q

private theorem scale (a b q : FourSpace) (v s : ℝ) (l : FourSpace) :
    core a b (s • q) v (s • l) = s^2 * core a b q v l := by
  simp only [core, oddPart, transverse, inner_sub_right, real_inner_smul_right,
    real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem core_bound (hd : 0 < d) (a b q : FourSpace) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Icc (0 : ℝ) 1, ∀ l : FourSpace,
      |core a b q v l| ≤ K * (‖l‖^2 + d) := by
  let f := fun x : ℝ × FourSpace × FourSpace => core a b x.2.1 x.1 x.2.2
  have c : Continuous f := by unfold f core oddPart transverse vpPair; fun_prop
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_closedBall (0 : FourSpace) ‖q‖).prod
      (isCompact_closedBall (0 : FourSpace) 1))).exists_bound_of_continuousOn c.continuousOn
  refine ⟨|B| * (2 + 2/d), by positivity, ?_⟩
  intro v hv l
  let s := (1+‖l‖)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have a1 : s • q ∈ closedBall (0 : FourSpace) ‖q‖ := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp))
  have a2 : s • l ∈ closedBall (0 : FourSpace) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le,
      show s = (1+‖l‖)⁻¹ from rfl, inv_mul_le_iff₀ (by positivity)]
    linarith
  have k := (hB (v,s • q,s • l) ⟨hv,a1,a2⟩).trans (le_abs_self B)
  dsimp only [f] at k
  rw [Real.norm_eq_abs, scale, abs_mul, abs_of_nonneg (sq_nonneg _),
    show s = (1+‖l‖)⁻¹ from rfl, inv_pow, inv_mul_le_iff₀ (by positivity)] at k
  apply k.trans
  rw [mul_comm _ |B|, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ 2 + 2*‖l‖^2 := by nlinarith [sq_nonneg (‖l‖-1)]
    _ ≤ _ := by
      field_simp
      nlinarith

private theorem split_parameter (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d)
    (a b q : FourSpace) (hv : v ∈ Icc (0 : ℝ) 1) (l : FourSpace) :
    parameter (gammaOf C) d a b q v l =
      4*⟪a,b⟫/(‖l‖^2+shiftMass d q v) + core a b q v l/(‖l‖^2+shiftMass d q v)^2 := by
  rw [parameter, translated_trace h hm hd.le]
  have e := shift_pos hd q hv
  unfold core traceRemainder
  field_simp
  ring

/-- The centered, regulated integrand with weights 1,-2,1. -/
def centered (G : Fin 4 → SpinMatrix 4) (d U : ℝ) (a b q : FourSpace) (v : ℝ)
    (l : FourSpace) :=
  twice (fun D => parameter G D a b q v l) d U

theorem parameter_cont (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d)
    (a b q : FourSpace) (hv : v ∈ Icc (0 : ℝ) 1) :
    Continuous (parameter (gammaOf C) d a b q v) := by
  have e := shift_pos hd q hv
  rw [funext (split_parameter h hm hd a b q hv)]
  unfold core
  fun_prop (disch := intro; positivity)

theorem centered_meas (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (a b q : FourSpace) : Measurable (Function.uncurry (centered (gammaOf C) d U a b q)) := by
  have aux (D : ℝ) (p : 0 < D) :
      Measurable (Function.uncurry (parameter (gammaOf C) D a b q)) := by
    unfold Function.uncurry parameter
    simp only [translated_trace h hm p.le]
    unfold traceRemainder oddPart transverse vpPair shiftMass
    fun_prop
  exact ((aux _ hd).sub (measurable_const.mul (aux (d+U) (by positivity)))).add
    (aux (d+2*U) (by positivity))

/-- A single L¹ majorant for the whole parameter interval. -/
theorem centered_bound (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (a b q : FourSpace) :
    ∃ f : FourSpace → ℝ, Integrable f ∧ ∀ v ∈ Icc (0 : ℝ) 1, ∀ l : FourSpace,
      ‖centered (gammaOf C) d U a b q v l‖ ≤ f l := by
  obtain ⟨K,hK,j⟩ := core_bound hd a b q
  let A := (2*|4*⟪a,b⟫| + 6*K)*U^2
  refine ⟨_, (Causal.radial_int hd).const_mul A, ?_⟩
  intro v hv l
  let D := ‖l‖^2+shiftMass d q v
  have p : 0 < ‖l‖^2+d := by positivity
  have t : ‖l‖^2+d ≤ D := add_le_add le_rfl
    (le_add_of_nonneg_right (mul_nonneg (vpPair_range hv).1 (sq_nonneg _)))
  have g := (j v hv l).trans (mul_le_mul_of_nonneg_left t hK)
  have r := difference_bound (p.trans_le t) hU (4*⟪a,b⟫) (core a b q v l) K g
  have e : centered (gammaOf C) d U a b q v l =
      twice (fun x => 4*⟪a,b⟫/x + core a b q v l/x^2) D U := by
    rw [centered, twice, twice]
    rw [split_parameter h hm hd a b q hv, split_parameter h hm (by positivity) a b q hv,
      split_parameter h hm (by positivity) a b q hv]
    unfold D shiftMass
    ring
  rw [Real.norm_eq_abs, e, ← div_eq_mul_one_div]
  exact r.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ p.le t 3))

theorem centered_int (h : Relativistic C m) (hm : m ≠ 0) (hd : 0 < d) (hU : 0 ≤ U)
    (a b q : FourSpace) (hv : v ∈ Icc (0 : ℝ) 1) :
    Integrable (centered (gammaOf C) d U a b q v) := by
  obtain ⟨_,i,j⟩ := centered_bound h hm hd hU a b q
  exact i.mono' ((centered_meas h hm hd hU a b q).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (Filter.Eventually.of_forall
      (j v hv))

end Zitter.Polarization
