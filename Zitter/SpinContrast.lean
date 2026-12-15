/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SectorOverlap

/-!
# The fixed spatial spin contrast of two rotating sectors

The matrix 1 + iX, where X exchanges the two halves, commutes
with the spatial velocity matrices. Its displacement flux is the
difference of the two Pauli spin densities, up to sign. It therefore
stays fixed while the sectors turn at different scalar rates.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}

private abbrev U : M :=
  !![1,0,Complex.I,0; 0,1,0,Complex.I; Complex.I,0,1,0; 0,Complex.I,0,1]

private theorem scalar_rotated (u : Col) :
    scalarDensity (U.mulVec u) = -4 * (sectorOverlap u).im := by
  simp [scalarDensity, sectorOverlap, U, CorrelationCircle.B, standardCoeffs,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
  ring

set_option maxHeartbeats 900000 in
-- Check three products of four-by-four matrices entry by entry.
private theorem U_commutes (i : Fin 3) :
    currentMatrix i.succ * U = U * currentMatrix i.succ := by
  rw [current_entries]
  fin_cases i <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    simp [U, A, standardCoeffs, Matrix.mul_apply, Fin.sum_univ_four]

theorem mulVec_smooth {n : WithTop ℕ∞} (r : M) (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n (fun x => r.mulVec (ψ x)) := by
  apply ContDiff.comp (g := fun u : Fin 4 → ℂ => r.mulVec u) _ hψ
  unfold Matrix.mulVec dotProduct
  fun_prop

theorem mulVec_first (r : M) (hψ : ContDiff ℝ 1 ψ) (i : Fin 4) (x : Spacetime) :
    firstD (fun y => r.mulVec (ψ y)) i x = r.mulVec (firstD ψ i x) :=
  (first_line ((mulVec_smooth r hψ).differentiable one_ne_zero) x i).unique
    (mulVec_line r (first_line (hψ.differentiable one_ne_zero) x i))

private theorem rotated_action (hψ : ContDiff ℝ 1 ψ) (q : ℝ) (a : Pot) (x : Spacetime) :
    spatialAction q a (fun y => U.mulVec (ψ y)) x = U.mulVec (spatialAction q a ψ x) := by
  have p (i : Fin 4) : kineticColumn q a (fun y => U.mulVec (ψ y)) i x =
      U.mulVec (kineticColumn q a ψ i x) := by
    rw [kineticColumn, mulVec_first U hψ, kineticColumn, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
  rw [spatialAction, spatialAction, Matrix.mulVec_neg, Matrix.mulVec_sum]
  simp_rw [p, Matrix.mulVec_mulVec, U_commutes]

set_option maxHeartbeats 1800000 in
-- Expand the three fluxes into real scalar polynomials.
private theorem fixed_pair (u : Col) (b m : ℝ) (i : Fin 3) :
    columnPair (U.mulVec u) ((K i).mulVec (U.mulVec
      ((-Complex.I) • (b • u + m • β₀.mulVec u)))) = 0 := by
  fin_cases i <;>
    simp only [columnPair, K, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Pi.smul_apply, Pi.add_apply, Pi.star_apply] <;>
    simp [U, β₀, A, CorrelationCircle.B, standardCoeffs, Complex.real_smul,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem rotated_orthogonal (u : Col) :
    columnPair (U.mulVec (β₀.mulVec u)) (β₀.mulVec (U.mulVec u)) = 0 := by
  simp [columnPair, U, β₀, CorrelationCircle.B, standardCoeffs, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
  ring

private theorem contrast_static (hψ : ContDiff ℝ 1 ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (hr : r ∈ Ioo 0 P) (i : Fin 3) (y : Space) :
    displacementFlux i (U.mulVec (ψ (slice t y))) =
      displacementFlux i (U.mulVec (ψ (slice r y))) := by
  let f (z : Spacetime) := displacementFlux i (U.mulVec (ψ z))
  have df : Differentiable ℝ f :=
    ((displacementFlux_smooth i).comp (mulVec_smooth _ hψ)).differentiable one_ne_zero
  apply interval_static (f := fun s => f (slice s y)) _ ht hr
  intro s hs
  obtain ⟨b,p⟩ := rate (slice s y) hs
  have g := displacement_line i
    (mulVec_line U (first_line (hψ.differentiable one_ne_zero) (slice s y) 0))
  simp only [zero_smul, add_zero, rate_velocity p, fixed_pair] at g
  have e := (first_line df (slice s y) 0).unique g
  exact e ▸ slice_time df s y

private theorem contrast_divergence (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (p : kineticColumn q a ψ 0 (slice t y) =
      c • ψ (slice t y) + d • β₀.mulVec (ψ (slice t y))) :
    ∑ i, pd (fun w => displacementFlux i (U.mulVec (ψ (slice t w)))) i y =
      c * (-4 * (sectorOverlap (ψ (slice t y))).im) := by
  have w := displacement_divergence (mulVec_smooth U hψ) q a t y
  rw [rotated_action hψ, spatialAction_time eq (hψ.differentiable one_ne_zero), p,
    show c • ψ (slice t y) + d • β₀.mulVec (ψ (slice t y)) - m • β₀.mulVec (ψ (slice t y)) =
      c • ψ (slice t y) + (d-m) • β₀.mulVec (ψ (slice t y)) by module,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, columnPair_swap, columnPair_add,
    columnPair_smul, columnPair_smul, rotated_orthogonal, mul_zero, add_zero] at w
  rw [w, ← scalar_rotated]
  rfl

/-- At fixed spatial position the shift times the imaginary overlap is
constant. No Maxwell equation or normalization enters this identity. -/
theorem shifted_overlap (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (hr : r ∈ Ioo 0 P)
    (p : kineticColumn q a ψ 0 (slice t y) =
      c • ψ (slice t y) + d • β₀.mulVec (ψ (slice t y)))
    (pr : kineticColumn q a ψ 0 (slice r y) =
      b • ψ (slice r y) + d • β₀.mulVec (ψ (slice r y))) :
    c * (sectorOverlap (ψ (slice t y))).im = b * (sectorOverlap (ψ (slice r y))).im := by
  have h := contrast_divergence eq hψ p
  have v (i : Fin 3) : (fun w => displacementFlux i (U.mulVec (ψ (slice t w)))) =
      (fun w => displacementFlux i (U.mulVec (ψ (slice r w)))) :=
    funext (contrast_static hψ rate ht hr i)
  simp_rw [v, contrast_divergence eq hψ pr] at h
  linarith

/-- The product has a smooth representative even at zeros.
Its definition never divides by a spinor entry. -/
theorem smooth_shifted_overlap (eq : DiracMatrixA m 1 q a ψ)
    (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y)) :
    ∃ g : Spacetime → ℝ, ContDiff ℝ 1 g ∧
      (∀ z : Spacetime, z 0 ∈ Ioo 0 P → ∀ c : ℝ, kineticColumn q a ψ 0 z =
        c • ψ z + d • β₀.mulVec (ψ z) → g z = c * (sectorOverlap (ψ z)).im) ∧
      ∀ s ∈ Ioo 0 P, ∀ r ∈ Ioo 0 P, ∀ y, g (slice s y) = g (slice r y) := by
  let w (z) := kineticColumn q a ψ 0 z - d • β₀.mulVec (ψ z)
  let g (z) := (star (ψ z 0) * w z 2 + star (ψ z 1) * w z 3).im
  have hw : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  have k : ContDiff ℝ 1 w := (smooth_kineticColumn ha hψ q 0).sub
    ((contDiff_const (c := d)).smul (mulVec_smooth β₀ hw))
  have h (i : Fin 4) : ContDiff ℝ 1 (fun z => star (ψ z i)) :=
    Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ (fun _ => ℂ) i).comp hw)
  have h' (i : Fin 4) : ContDiff ℝ 1 (fun z => w z i) :=
    (contDiff_apply ℝ (fun _ => ℂ) i).comp k
  have gc : ContDiff ℝ 1 g :=
    Complex.imCLM.contDiff.comp (((h 0).mul (h' 2)).add ((h 1).mul (h' 3)))
  have prod (z : Spacetime) (c : ℝ)
      (p : kineticColumn q a ψ 0 z = c • ψ z + d • β₀.mulVec (ψ z)) :
      g z = c * (sectorOverlap (ψ z)).im := by
    simp only [g, w, p, add_sub_cancel_right, Pi.smul_apply, sectorOverlap,
      mul_smul_comm, ← smul_add, Complex.smul_im, smul_eq_mul]
  refine ⟨g, gc, fun z _ => prod z, ?_⟩
  intro s hs r hr y
  obtain ⟨j, hj⟩ := rate (slice s y) hs
  obtain ⟨l, hl⟩ := rate (slice r y) hr
  rw [prod _ _ hj, prod _ _ hl]
  exact shifted_overlap eq hw rate hs hr hj hl

end Zitter.SelfField
