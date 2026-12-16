/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MaxwellScaling
import Zitter.Torque

/-!
# Stress exchange from the sourced Maxwell equations

Indices of potentials and currents are upper. The field strength Fᵢⱼ
has lower indices. All derivatives here are of C² fields. Rationalized
units, signature (+,−,−,−). The Maxwell stress uses both upper indices.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate derivative of a smooth space-time field. -/
def firstD (f : Spacetime → E) (i : Fin 4) (x : Spacetime) : E := fderiv ℝ f x (basis i)

/-- Hessian evaluated on the two coordinate directions. -/
def secondD (f : Spacetime → E) (i j : Fin 4) (x : Spacetime) : E :=
  fderiv ℝ (fderiv ℝ f) x (basis i) (basis j)

theorem first_line {f : Spacetime → E} (h : Differentiable ℝ f) (x : Spacetime) (i : Fin 4) :
    HasDerivAt (fun r : ℝ => f (x + r • basis i)) (firstD f i x) 0 :=
  hasDerivAt_partial (h x) i

theorem second_line {f : Spacetime → E} (h : ContDiff ℝ 2 f) (x : Spacetime) (i j : Fin 4) :
    HasDerivAt (fun r : ℝ => firstD f j (x + r • basis i)) (secondD f i j x) 0 := by
  have d : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right le_rfl
  simpa [firstD, secondD] using
    (first_line (d.differentiable one_ne_zero) x i).clm_apply (hasDerivAt_const 0 (basis j))

theorem second_swap {f : Spacetime → E} (h : ContDiff ℝ 2 f) (x : Spacetime) (i j : Fin 4) :
    secondD f i j x = secondD f j i x :=
  (h.contDiffAt.isSymmSndFDerivAt (by simp)) (basis i) (basis j)

end Coordinates

private abbrev Potential := Spacetime → Spacetime
private abbrev Wave := Spacetime → Fin 4 → ℂ

/-- Fᵢⱼ = ∂ᵢAⱼ − ∂ⱼAᵢ. -/
def strength (A : Potential) (i j : Fin 4) (x : Spacetime) : ℝ :=
  η j * firstD A i x j - η i * firstD A j x i

/-- Coordinate derivative ∂ₖ Fᵢⱼ. -/
def dStrength (A : Potential) (k i j : Fin 4) (x : Spacetime) : ℝ :=
  η j * secondD A k i x j - η i * secondD A k j x i

variable {A : Potential} {ψ : Wave} {q : ℝ}

theorem strength_line (ha : ContDiff ℝ 2 A) (x : Spacetime) (k i j : Fin 4) :
    HasDerivAt (fun r : ℝ => strength A i j (x + r • basis k)) (dStrength A k i j x) 0 :=
  ((hasDerivAt_pi.mp (second_line ha x k i) j).const_mul (η j)).sub
    ((hasDerivAt_pi.mp (second_line ha x k j) i).const_mul (η i))

theorem strength_swap (A : Potential) (i j : Fin 4) (x : Spacetime) :
    strength A i j x = -strength A j i x := by unfold strength; ring

theorem strength_cyclic (ha : ContDiff ℝ 2 A) (x : Spacetime) (k i j : Fin 4) :
    dStrength A k i j x + dStrength A i j k x = dStrength A j i k x := by
  unfold dStrength
  rw [second_swap ha x i k, second_swap ha x j k, second_swap ha x j i]
  ring

/-- Differentiate the Lorenz gauge and subtract this zero term from □A. -/
theorem MaxwellSource.divergence (src : MaxwellSource q A ψ) (ha : ContDiff ℝ 2 A)
    (x : Spacetime) (j : Fin 4) :
    ∑ i, η i * dStrength A i i j x = q * η j * waveCurrent (ψ x) j := by
  obtain ⟨D, h⟩ := src
  have hd : D = firstD A := by
    funext i y
    obtain ⟨_, h₁, _, _⟩ := h y
    exact (h₁ i).1.unique (first_line (ha.differentiable (by decide)) y i)
  subst D
  have gauge (y) : ∑ i, firstD A i y i = 0 := by
    obtain ⟨_, _, g, _⟩ := h y
    exact g
  have gd : HasDerivAt (fun r : ℝ => ∑ i, firstD A i (x + r • basis j) i)
      (∑ i, secondD A j i x i) 0 :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.mp (second_line ha x j i) i
  simp only [gauge] at gd
  have gz := gd.unique (hasDerivAt_const _ _)
  obtain ⟨E, e, _, w⟩ := h x
  have de (i) : E i = secondD A i i x := (e i).2.unique (second_line ha x i i)
  have wave := congrFun w j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, de] at wave
  have point (i) : η i * dStrength A i i j x =
      η j * (η i * secondD A i i x j) - secondD A j i x i := by
    rw [dStrength, second_swap ha x i j]
    linear_combination -secondD A j i x i * η_mul_self i
  simp only [point, Finset.sum_sub_distrib, ← Finset.mul_sum, wave, gz]
  ring

private def invariant (A : Potential) (x : Spacetime) : ℝ :=
  ∑ i, ∑ k, (η i * η k) * (strength A i k x * strength A i k x)

/-- Maxwell stress-energy, upper indices. The potential already contains
the charge. The factor 1/4 is for four space-time dimensions. -/
def radiationStress (A : Potential) (i j : Fin 4) (x : Spacetime) : ℝ :=
  η j * ((if i = j then invariant A x / 4 else 0) -
    ∑ k, (η i * η k) * (strength A i k x * strength A j k x))

/-- The electromagnetic stress is quadratic in the field strength. -/
theorem radiationStress_homogeneous {B : Potential} {x y : Spacetime} {c : ℝ}
    (h : ∀ i j, strength A i j x = c * strength B i j y) (i j : Fin 4) :
    radiationStress A i j x = c^2 * radiationStress B i j y := by
  have prod (i j k : Fin 4) :
      (η i * η k) * (strength A i k x * strength A j k x) =
      c^2 * ((η i * η k) * (strength B i k y * strength B j k y)) := by
    rw [h, h]
    ring
  simp only [radiationStress, invariant, prod, ← Finset.mul_sum]
  split <;> ring

theorem radiation_trace (A : Potential) (x : Spacetime) :
    ∑ i, η i * radiationStress A i i x = 0 := by
  simp only [radiationStress, ite_true, ← mul_assoc (η _) (η _), η_mul_self,
    one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, invariant]
  norm_num
  ring

private def invariantSlope (A : Potential) (x : Spacetime) (j : Fin 4) : ℝ :=
  ∑ i, ∑ k, (η i * η k) * (strength A i k x * dStrength A j i k x)

private theorem invariant_line (ha : ContDiff ℝ 2 A) (x : Spacetime) (j : Fin 4) :
    HasDerivAt (fun r : ℝ => invariant A (x + r • basis j) / 4)
      (invariantSlope A x j / 2) 0 := by
  have h (i k) : HasDerivAt
      (fun r : ℝ => η i * η k * (strength A i k (x + r • basis j) *
        strength A i k (x + r • basis j)))
      (2 * (η i * η k * (strength A i k x * dStrength A j i k x))) 0 := by
    have b := strength_line ha x j i k
    have c := (b.mul b).const_mul (η i * η k)
    simp only [zero_smul, add_zero] at c
    convert c using 1
    ring
  have d := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => h i k))).div_const (4 : ℝ)
  simp only [← Finset.mul_sum] at d
  convert d using 1
  · rfl
  unfold invariantSlope
  ring

private theorem invariant_cancel (ha : ContDiff ℝ 2 A) (x : Spacetime) (j : Fin 4) :
    invariantSlope A x j / 2 =
      ∑ i, ∑ k, (η i * η k) * (strength A i k x * dStrength A i j k x) := by
  let w i k := (η i * η k) * (strength A i k x * dStrength A i j k x)
  have e (i k) : (η i * η k) * (strength A i k x * dStrength A j i k x) =
      w i k + w k i := by
    unfold w
    rw [← strength_cyclic ha x k i j, strength_swap A k i]
    unfold dStrength
    ring
  unfold invariantSlope
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i k => w k i)]
  change _ = ∑ i, ∑ k, w i k
  ring

private def radiationSlope (A : Potential) (x : Spacetime) (i j : Fin 4) : ℝ :=
  η j * ((if i = j then invariantSlope A x i / 2 else 0) -
    ∑ k, (η i * η k) * (dStrength A i i k x * strength A j k x +
      strength A i k x * dStrength A i j k x))

private theorem radiation_line (ha : ContDiff ℝ 2 A) (x : Spacetime) (i j : Fin 4) :
    HasDerivAt (fun r : ℝ => radiationStress A i j (x + r • basis i))
      (radiationSlope A x i j) 0 := by
  have b : HasDerivAt (fun r : ℝ => if i = j then invariant A (x + r • basis i) / 4 else 0)
      (if i = j then invariantSlope A x i / 2 else 0) 0 := by
    by_cases h : i = j
    · simp only [h, ite_true]
      exact invariant_line ha x j
    · simp only [h, ite_false]
      exact hasDerivAt_const _ _
  have c := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((strength_line ha x i i k).mul (strength_line ha x i j k)).const_mul (η i * η k)
  simp only [zero_smul, add_zero] at c
  exact (b.sub c).const_mul (η j)

/-- The Maxwell tensor loses exactly the Lorentz force imparted to matter. -/
theorem radiation_exchange (src : MaxwellSource q A ψ) (ha : ContDiff ℝ 2 A)
    (x : Spacetime) (j : Fin 4) :
    ∃ d : Spacetime,
      (∀ i, HasDerivAt (fun r : ℝ => radiationStress A i j (x + r • basis i)) (d i) 0) ∧
      ∑ i, d i = -η j * ∑ k, q * strength A j k x * waveCurrent (ψ x) k := by
  refine ⟨fun i => radiationSlope A x i j, fun i => radiation_line ha x i j, ?_⟩
  have e (k) :
      (∑ i, η i * η k * (dStrength A i i k x * strength A j k x)) =
        q * strength A j k x * waveCurrent (ψ x) k := by
    calc
      _ = (∑ i, η i * dStrength A i i k x) * (η k * strength A j k x) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [src.divergence ha]
        linear_combination q * strength A j k x * waveCurrent (ψ x) k * η_mul_self k
  simp only [radiationSlope, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum (a := η j),
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [invariant_cancel ha, Finset.sum_comm
    (f := fun i k => η i * η k * (dStrength A i i k x * strength A j k x))]
  simp only [e]
  ring

/-- The energy density is half the sum of the squares of the six
independent electric and magnetic components of F. -/
theorem radiation_energy (A : Potential) (x : Spacetime) :
    2 * radiationStress A 0 0 x =
    strength A 1 0 x ^ 2 + strength A 2 0 x ^ 2 + strength A 3 0 x ^ 2 +
    strength A 1 2 x ^ 2 + strength A 2 3 x ^ 2 + strength A 3 1 x ^ 2 := by
  have z (i) : strength A i i x = 0 := by rw [strength, sub_self]
  simp only [radiationStress, invariant, Fin.sum_univ_four, z, ite_true,
    strength_swap A 0 1, strength_swap A 0 2, strength_swap A 0 3,
    strength_swap A 2 1, strength_swap A 3 2, strength_swap A 1 3,
    η, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem radiation_nonneg (a : Potential) (x : Spacetime) :
    0 ≤ radiationStress a 0 0 x := by
  have h := radiation_energy a x
  nlinarith [sq_nonneg (strength a 1 0 x), sq_nonneg (strength a 2 0 x),
    sq_nonneg (strength a 3 0 x), sq_nonneg (strength a 1 2 x),
    sq_nonneg (strength a 2 3 x), sq_nonneg (strength a 3 1 x)]

private theorem electric_zero {a : Potential} {x : Spacetime} (h : radiationStress a 0 0 x = 0)
    (i : Fin 4) : strength a i 0 x = 0 := by
  have e := radiation_energy a x
  rw [h, mul_zero] at e
  have z := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp e.symm
  have y := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp z.1
  have t := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp y.1
  have u := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp t.1
  have v := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp u.1
  fin_cases i
  · rw [strength]; exact sub_self _
  · exact sq_eq_zero_iff.mp v.1
  · exact sq_eq_zero_iff.mp v.2
  · exact sq_eq_zero_iff.mp u.2

/-- A single spatial slice with vanishing electromagnetic energy is
incompatible with nonzero charge. The time derivative of F₀₀ vanishes
identically, so Gauss's law needs no condition on neighbouring slices. -/
theorem MaxwellSource.no_empty_field (src : MaxwellSource q A ψ) (ha : ContDiff ℝ 2 A)
    (hq : q ≠ 0) (t : ℝ) (hn : (∫ x, waveCurrent (ψ (slice t x)) 0) = 1)
    (hz : ∀ x, radiationStress A 0 0 (slice t x) = 0) : False := by
  have current (x : Space) : waveCurrent (ψ (slice t x)) 0 = 0 := by
    have e := src.divergence ha (slice t x) 0
    have f (i) : dStrength A i i 0 (slice t x) = 0 := by
      cases i using Fin.cases
      · rw [dStrength, sub_self]
      · rename_i k
        have h := strength_line ha (slice t x) k.succ k.succ 0
        have h0 (r : ℝ) : strength A k.succ 0 (slice t x + r • basis k.succ) = 0 := by
          rw [← slice_add_smul]
          exact electric_zero (hz _) _
        simp only [h0] at h
        exact h.unique (hasDerivAt_const _ _)
    simp only [f, mul_zero, Finset.sum_const_zero, show η 0 = 1 from rfl, mul_one] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hq
  simp only [current, MeasureTheory.integral_zero] at hn
  exact zero_ne_one hn

end Zitter.SelfField
