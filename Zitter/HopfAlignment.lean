/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.KineticComponent

/-!
# A finite Hopf zero mode has only one spin direction

For g > 0 a component with opposite spin has strictly positive
Laplacian of its squared modulus wherever nonzero. Its possible
quadratic growth relative to the unrotated density is exactly
covered by the weighted cutoff argument.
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

theorem density_sum_sq (u : Col) : waveCurrent u 0 = ∑ i, ‖u i‖ ^ 2 := by
  change (star u ⬝ᵥ u).re = _
  rw [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]

theorem component_bound (u : Col) (j : Fin 4) : ‖u j‖ ^ 2 ≤ waveCurrent u 0 := by
  rw [density_sum_sq]
  exact Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)

theorem lossDen_bound (t : ℝ) (y : Space) :
    lossDen (slice t y) ≤ (1 + ‖y‖ ^ 2) * 3 := by
  have e : lossDen (slice t y) = 1 + radius3 y ^ 2 := by
    simp [radius3_sq, lossDen, slice, Fin.sum_univ_three, add_assoc]
  have p := pow_le_pow_left₀ ((norm_nonneg _).trans (radius3_compare y).1)
    (radius3_compare y).2 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at p
  rw [e]
  linarith

/-- A component density in the affine frame cannot be strictly
subharmonic anywhere on a finite slice if it is subharmonic everywhere. -/
theorem frame_component_flat (hψ : ContDiff ℝ 2 ψ)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (j : Fin 4)
    (hn : ∀ y, 0 ≤ spatialLaplacian (fun z => ‖spinComponents ψ (slice t z) j‖ ^ 2) y)
    (y : Space) : spatialLaplacian (fun z => ‖spinComponents ψ (slice t z) j‖ ^ 2) y = 0 := by
  have h := ((contDiff_pi.mp (frame_spatial_smooth hψ) j).norm_sq ℂ).comp (slice_two t)
  refine weighted_laplacian_zero h (hi.const_mul 3) ?_ hn y
  intro z
  simp only [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
  apply (component_bound _ j).trans
  rw [spinFrame_density, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lossDen_bound t z) (density_nonneg _)

theorem frame_component_laplacian (hq : q ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (j : Fin 4) (s : ℝ) (e : ∀ u : Col, (blockSpin 2).mulVec u j = s • u j)
    (y : Space) :
    let a := hopfPotential q g
    let x := slice t y
    spatialLaplacian (fun z => ‖spinComponents ψ (slice t z) j‖ ^ 2) y =
      2 * ((∑ i, ‖pauliMomentum q a (spinComponents ψ) i x j‖ ^ 2) - 4*g / lossDen x ^ 2 * s *
        ‖spinComponents ψ x j‖ ^ 2) := by
  intro a x
  have ha : ContDiff ℝ 1 a := (hopfPotential_smooth hq g).of_le (by decide)
  have h : ContDiff ℝ 2 (spinComponents ψ) := frame_spatial_smooth hψ
  have k := frame_square hq hψ zero y
  dsimp only at k
  have b (u : ℂ) (v : ℝ) : (star u * v • s • u).re = v * s * ‖u‖ ^ 2 := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.real_smul]
    ring
  rw [component_laplacian ha h q, k, Pi.smul_apply, e, b]

/-- Spin alignment is forced on each half separately. No symmetry,
separation of variables, decay rate or time equation is assumed. -/
theorem hopf_spin_alignment (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (y : Space) :
    spinComponents ψ (slice t y) 1 = 0 ∧ spinComponents ψ (slice t y) 3 = 0 := by
  have d (j : Fin 4) (e : ∀ u : Col, (blockSpin 2).mulVec u j = (-1 : ℝ) • u j) :
      spinComponents ψ (slice t y) j = 0 := by
    have ge (z : Space) :
        2 * (4*g / lossDen (slice t z) ^ 2 * ‖spinComponents ψ (slice t z) j‖ ^ 2) ≤
          spatialLaplacian (fun w => ‖spinComponents ψ (slice t w) j‖ ^ 2) z := by
      rw [frame_component_laplacian hq hψ zero j (-1) e]
      rw [mul_neg_one, neg_mul, sub_neg_eq_add]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg _)) (by norm_num)
    have h := frame_component_flat hψ hi j (fun z => le_trans (by positivity) (ge z)) y
    have b := (ge y).trans_eq h
    by_contra h0
    have hz := norm_pos_iff.mpr h0
    have hp := lossDen_pos (slice t y)
    exact (not_lt.mpr b) (by positivity)
  constructor <;> apply d <;> intro u <;>
    simp [blockSpin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end Zitter.SelfField
