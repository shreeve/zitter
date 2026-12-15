/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MeanSpeed

/-!
# Coulomb and concentration estimates from density integration by parts

Write dμ = ρ dx and w = ∇√ρ / √ρ off the nodes. Its mean vanishes and its
second moment is bounded by the kinetic norm squared. The integration-by-parts
identities relating w to the fields under test are named inputs. This file
works with a probability law and real inner products, independently of the
stationary Dirac equation.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory
open scoped RealInnerProductSpace

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integration against a field of length at most one. For the outward
unit field at a point, integration by parts identifies the mean on the left
with minus the Coulomb potential at that point. -/
theorem direction_bound (μ : Measure X) [IsProbabilityMeasure μ] (u w : X → H)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1)
    (hi : Integrable (fun x => ⟪u x, w x⟫) μ)
    (hw : Integrable (fun x => ‖w x‖ ^ 2) μ) :
    (∫ x, ⟪u x, w x⟫ ∂μ)^2 ≤ ∫ x, ‖w x‖ ^ 2 ∂μ := by
  let a := ∫ x, ⟪u x, w x⟫ ∂μ
  have t := integral_mono_ae (hi.const_mul (2*a)) ((integrable_const (a^2)).add hw) (by
    filter_upwards [hu] with x hx
    change 2*a*⟪u x, w x⟫ ≤ a^2 + ‖w x‖^2
    have l := (abs_real_inner_le_norm (u x) (w x)).trans
      ((mul_le_mul_of_nonneg_right hx (norm_nonneg (w x))).trans_eq (one_mul _))
    nlinarith [sq_nonneg (a - ⟪u x, w x⟫), sq_abs ⟪u x, w x⟫, abs_nonneg ⟪u x, w x⟫])
  simp only [Pi.add_apply] at t
  rw [integral_const_mul, integral_add (integrable_const _) hw, integral_const, probReal_univ,
    one_smul] at t
  unfold a at t
  linarith

private theorem pair_variance [CompleteSpace H] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → H) (hi : Integrable w μ) (hs : Integrable (fun x => ‖w x‖ ^ 2) μ) :
    Integrable (fun z : X × X => ‖w z.1 - w z.2‖ ^ 2) (μ.prod μ) ∧
    (∫ z : X × X, ‖w z.1 - w z.2‖ ^ 2 ∂μ.prod μ) =
      2 * ((∫ x, ‖w x‖ ^ 2 ∂μ) - ‖∫ x, w x ∂μ‖^2) := by
  have hcross : Integrable (fun z : X × X => ⟪w z.1, w z.2⟫) (μ.prod μ) :=
    hi.op_fst_snd (op := fun a b => ⟪a, b⟫) (by unfold Function.uncurry; fun_prop)
      ⟨1, fun a b => by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm a b⟩ hi
  have hadd := ((hs.comp_fst μ).sub (hcross.const_mul 2)).add (hs.comp_snd μ)
  simp only [norm_sub_sq_real]
  refine ⟨hadd, ?_⟩
  erw [integral_add ((hs.comp_fst μ).sub (hcross.const_mul 2)) (hs.comp_snd μ),
    integral_sub (hs.comp_fst μ) (hcross.const_mul 2), integral_const_mul,
    integral_prod _ (hs.comp_fst μ), integral_prod _ (hs.comp_snd μ), integral_prod _ hcross]
  simp only [integral_const, probReal_univ, one_smul, integral_inner hi]
  rw [show (∫ x, ⟪w x, ∫ y, w y ∂μ⟫ ∂μ) = ‖∫ x, w x ∂μ‖^2 by
    simp only [real_inner_comm (∫ y, w y ∂μ), integral_inner hi, real_inner_self_eq_norm_sq]]
  ring

/-- An antisymmetric direction only sees the differences in the two values
of w. The mean need not vanish. This applies both to the Coulomb estimate
and to the self-field correction to the magnetic moment. -/
theorem antisymmetric_bound [CompleteSpace H] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → H) (u : X × X → H)
    (hi : Integrable w μ) (hs : Integrable (fun x => ‖w x‖ ^ 2) μ)
    (hu : ∀ z, ‖u z‖ ≤ 1) (ha : ∀ z, u z.swap = -u z)
    (hj : Integrable (fun z => ⟪u z, w z.1⟫) (μ.prod μ)) :
    2 * (∫ z, ⟪u z, w z.1⟫ ∂μ.prod μ)^2 ≤
      (∫ x, ‖w x‖ ^ 2 ∂μ) - ‖∫ x, w x ∂μ‖^2 := by
  let f := fun z => ⟪u z, w z.1⟫
  have e : (fun z => ⟪u z, w z.1 - w z.2⟫) = fun z => f z + f z.swap := by
    funext z
    simp only [f, ha, inner_neg_left, Prod.fst_swap, sub_eq_add_neg,
      inner_add_right, inner_neg_right]
  obtain ⟨hw, hw2⟩ := pair_variance μ w hi hs
  have a := direction_bound (μ.prod μ) u (fun z => w z.1 - w z.2)
    (ae_of_all _ hu) (by rw [e]; exact hj.add hj.swap) hw
  erw [e, integral_add hj hj.swap, hw2] at a
  have swap := integral_prod_swap (μ := μ) (ν := μ) f
  simp only [Function.comp_apply, ← show f = fun z => ⟪u z, w z.1⟫ from rfl, swap] at a
  change 2 * (∫ z, f z ∂μ.prod μ)^2 ≤ _
  linarith

/-- Symmetrizing the two copies of the normalized density improves the
one-centre Coulomb constant by √2. The hypothesis pairIBP is integration by
parts against the unit difference vector. C is the double Coulomb integral. -/
theorem pair_coulomb [CompleteSpace H] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → H) (u : X × X → H) {C P : ℝ}
    (hi : Integrable w μ) (hs : Integrable (fun x => ‖w x‖ ^ 2) μ)
    (h0 : ∫ x, w x ∂μ = 0) (hp : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ P ^ 2)
    (hu : ∀ᵐ z ∂μ.prod μ, ‖u z‖ ≤ 1)
    (hj : Integrable (fun z => ⟪u z, w z.1 - w z.2⟫) (μ.prod μ))
    (pairIBP : (∫ z, ⟪u z, w z.1 - w z.2⟫ ∂μ.prod μ) = -2 * C) :
    2 * C^2 ≤ P^2 := by
  obtain ⟨h, e⟩ := pair_variance μ w hi hs
  have b := direction_bound (μ.prod μ) u (fun z => w z.1 - w z.2) hu hj h
  rw [pairIBP, e, h0, norm_zero] at b
  linarith

/-- The three-dimensional uncertainty bound about any chosen centre.
r is the displacement and w is the logarithmic amplitude gradient. The
input −3/2 is integration by parts against the displacement vector. -/
theorem spread_bound (μ : Measure X) (r w : X → H) {P R : ℝ}
    (hi : Integrable (fun x => ⟪r x, w x⟫) μ)
    (hr : Integrable (fun x => ‖r x‖ ^ 2) μ)
    (hw : Integrable (fun x => ‖w x‖ ^ 2) μ)
    (hR : (∫ x, ‖r x‖ ^ 2 ∂μ) = R ^ 2) (hP : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ P ^ 2)
    (radialIBP : (∫ x, ⟪r x, w x⟫ ∂μ) = -3 / 2) :
    9 ≤ 4 * R^2 * P^2 := by
  have c (a : ℝ) : -3*a ≤ a^2 * R^2 + P^2 := by
    have h := integral_mono (hi.const_mul (2*a)) ((hr.const_mul (a^2)).add hw) (by
      intro x
      change 2*a*⟪r x, w x⟫ ≤ a^2 * ‖r x‖^2 + ‖w x‖^2
      have q := sq_nonneg ‖a • r x - w x‖
      rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_smul_left] at q
      linarith)
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, radialIBP, integral_add (hr.const_mul _) hw, integral_const_mul,
      hR] at h
    linarith
  have hn : R ≠ 0 := by
    intro e
    have l := c (-(P^2+1))
    rw [e] at l
    nlinarith
  have h := c (-3/(2*R ^ 2))
  field_simp at h
  rw [div_le_div_iff_of_pos_right (sq_pos_of_ne_zero hn)] at h
  linarith

/-- Continuous three-dimensional test field r/R² inside the ball and r/|r|²
outside. R must be positive for its use as a ball test. -/
def ballField (R : ℝ) (r : H) : H := (max (R ^ 2) (‖r‖^2))⁻¹ • r

/-- Divergence off the boundary, with the exterior value on the sphere.
The weak integration-by-parts input below uses a law charging no sphere. -/
def ballDiv (R : ℝ) (r : H) : ℝ := if ‖r‖ < R then 3 / R^2 else 1 / ‖r‖^2

/-- The field gives a strictly positive lower bound inside and zero outside.
The second clause is the non-example for extending the positive bound globally. -/
theorem ball_gap {R : ℝ} (hR : 0 < R) (r : H) :
    (‖r‖ < R → 2/R^2 ≤ ballDiv R r - ‖ballField R r‖^2) ∧
    (R ≤ ‖r‖ → ballDiv R r - ‖ballField R r‖^2 = 0) := by
  unfold ballField ballDiv
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  constructor
  · intro h
    have l := pow_le_pow_left₀ (norm_nonneg _) h.le 2
    rw [ite_eq_left h, max_eq_left l]
    field_simp
    nlinarith
  · intro h
    have n := hR.trans_le h
    rw [ite_eq_right h.not_gt, max_eq_right (pow_le_pow_left₀ hR.le h 2)]
    field_simp
    ring

/-- A local estimate, independent of symmetry and of the choice of centre.
The input ballIBP is the weak density identity for the continuous ball field. -/
theorem ball_mass (μ : Measure X) [IsProbabilityMeasure μ] (r w : X → H)
    {P R : ℝ} (hR : 0 < R) (hB : MeasurableSet {x | ‖r x‖ < R})
    (hw : Integrable (fun x => ‖w x‖ ^ 2) μ)
    (hP : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ P ^ 2)
    (hd : Integrable (fun x => ballDiv R (r x)) μ)
    (hi : Integrable (fun x => ⟪ballField R (r x), w x⟫) μ)
    (ballIBP : (∫ x, ballDiv R (r x) ∂μ) =
      -2 * ∫ x, ⟪ballField R (r x), w x⟫ ∂μ) :
    2 * μ.real {x | ‖r x‖ < R} ≤ R^2 * P^2 := by
  let B := {x | ‖r x‖ < R}
  have hm := integral_mono ((integrable_const (2/R ^ 2)).indicator hB)
      ((hw.add hd).add (hi.const_mul 2)) (by
    intro x
    change B.indicator (fun _ => 2/R ^ 2) x ≤ ‖w x‖^2 + ballDiv R (r x) +
      2 * ⟪ballField R (r x), w x⟫
    have q := sq_nonneg ‖ballField R (r x) + w x‖
    rw [norm_add_sq_real] at q
    by_cases h : ‖r x‖ < R
    · rw [Set.indicator_of_mem (show x ∈ B from h)]
      linarith [(ball_gap hR (r x)).1 h]
    · rw [Set.indicator_of_notMem (show x ∉ B from h)]
      linarith [(ball_gap hR (r x)).2 (not_lt.mp h)])
  simp only [Pi.add_apply] at hm
  erw [integral_indicator_const _ hB, smul_eq_mul, integral_add (hw.add hd) (hi.const_mul _),
    integral_add hw hd, integral_const_mul, ballIBP] at hm
  have ht : μ.real B * (2/R ^ 2) ≤ P^2 := by unfold B; linarith
  field_simp at ht
  unfold B at ht
  linarith

end Zitter.SelfField
