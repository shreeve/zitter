/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChargeCancellation
import Zitter.SpatialLaplacian

/-!
# The squared norm of a free spatial Dirac wave is subharmonic

No spectral or boundary condition is imposed. The second derivatives
of the components cancel by the Clifford relations.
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

private theorem free_spatial_sum (u : Spinor) (z : Spacetime)
    (p : spatialAction 0 0 u z = 0) :
    ∑ i : Fin 3, (A i).mulVec (firstD u i.succ z) = 0 := by
  have e (i : Fin 3) : currentMatrix i.succ = A i := by rw [current_entries]; fin_cases i <;> rfl
  simp only [spatialAction, kineticColumn, zero_mul, zero_smul, sub_zero,
    Matrix.mulVec_smul, ← Finset.smul_sum, neg_eq_zero, e] at p
  exact (smul_eq_zero.mp p).resolve_left Complex.I_ne_zero

private theorem contracted_hessian (hψ : ContDiff ℝ 2 ψ)
    (h : ∀ᶠ z in 𝓝 x, spatialAction 0 0 ψ z = 0) (j : Fin 3) :
    ∑ i : Fin 3, (A j * A i).mulVec (secondD ψ j.succ i.succ x) = 0 := by
  have w := HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin 3 => fun _ =>
    mulVec_line (A i) (second_line hψ x j.succ i.succ)
  have l : Tendsto (fun r : ℝ => x + r • basis j.succ) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun r : ℝ => x + r • basis j.succ) by fun_prop).tendsto 0
  have k : ∑ i : Fin 3, (A i).mulVec (secondD ψ j.succ i.succ x) = 0 := by
    apply w.unique
    apply (hasDerivAt_const (0:ℝ) (0:Col)).congr_of_eventuallyEq
    filter_upwards [l.eventually h] with r hr
    exact free_spatial_sum ψ _ hr
  simpa only [Matrix.mulVec_sum, Matrix.mulVec_mulVec, Matrix.mulVec_zero] using
    congrArg (A j).mulVec k

/-- Squaring the free spatial operator makes every component
harmonic on a patch. This implication is local in space-time. -/
theorem free_harmonic (hψ : ContDiff ℝ 2 ψ)
    (h : ∀ᶠ z in 𝓝 x, spatialAction 0 0 ψ z = 0) :
    ∑ i : Fin 3, secondD ψ i.succ i.succ x = 0 := by
  let G (i j : Fin 3) := (A i * A j).mulVec (secondD ψ i.succ j.succ x)
  have eq (i) : ∑ j, G i j = 0 := contracted_hessian hψ h i
  have swap (i j : Fin 3) (e : i ≠ j) : G j i = -G i j := by
    have k : A j * A i = -(A i * A j) := standard_relations.anti _ _ (mt Fin.succ_inj.mp e.symm)
    unfold G
    rw [second_swap hψ, k, Matrix.neg_mulVec]
  have d (i : Fin 3) : G i i = secondD ψ i.succ i.succ x := by
    unfold G; rw [show A i * A i = 1 from standard_relations.square _, Matrix.one_mulVec]
  have z : ∑ i, ∑ j, G i j = 0 := by simp [eq]
  simp only [Fin.sum_univ_three, swap 0 1 (by decide), swap 0 2 (by decide),
    swap 1 2 (by decide), d] at z ⊢
  linear_combination (norm := abel) z

private theorem second_density (hψ : ContDiff ℝ 2 ψ) (x : Spacetime) (j : Fin 4) :
    secondD (fun z => waveCurrent (ψ z) 0) j j x =
      2 * (waveCurrent (firstD ψ j x) 0 + columnPair (ψ x) (secondD ψ j j x)) := by
  have h : ContDiff ℝ 2 (fun z => waveCurrent (ψ z) 0) := (smooth_current_order 2 0).comp hψ
  have e (z : Spacetime) : firstD (fun z => waveCurrent (ψ z) 0) j z =
      2 * columnPair (ψ z) (firstD ψ j z) := by
    rw [current_derivative (hψ.of_le (by decide)), current_entries,
      Matrix.cons_val_zero, Matrix.one_mulVec]
  have a := second_line h x j j
  simp only [e] at a
  have b := (inner_line (first_line (hψ.differentiable (by decide)) x j)
    (second_line hψ x j j)).const_mul 2
  simp only [zero_smul, add_zero, Complex.add_re] at b
  exact a.unique b

private theorem second_slice {f : Spacetime → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ) (y : Space) (i : Fin 3) :
    pd (pd (fun z => f (slice t z)) i) i y = secondD f i.succ i.succ (slice t y) := by
  have h : pd (fun z => f (slice t z)) i = fun z => firstD f i.succ (slice t z) :=
    funext fun z => pd_slice (hf.differentiable (by decide)) t z i
  have d := (smooth_partial hf i.succ).differentiable one_ne_zero
  rw [h, pd_slice d]
  exact (first_line d (slice t y) i.succ).unique (second_line hf (slice t y) i.succ i.succ)

/-- The density of a local free spatial wave has nonnegative
Laplacian, exactly twice the squared spatial gradient. -/
theorem free_density_laplacian (hψ : ContDiff ℝ 2 ψ)
    (h : ∀ᶠ z in 𝓝 (slice t y), spatialAction 0 0 ψ z = 0) :
    spatialLaplacian (fun z => waveCurrent (ψ (slice t z)) 0) y =
      2 * ∑ i : Fin 3, waveCurrent (firstD ψ i.succ (slice t y)) 0 := by
  have hd : ContDiff ℝ 2 (fun z => waveCurrent (ψ z) 0) := (smooth_current_order 2 0).comp hψ
  have p := congrArg (fun v => columnPair (ψ (slice t y)) v) (free_harmonic hψ h)
  simp only [columnPair, dotProduct_sum, Complex.re_sum, dotProduct_zero, Complex.zero_re] at p
  simp only [spatialLaplacian, second_slice hd, second_density hψ, ← Finset.mul_sum,
    Finset.sum_add_distrib, columnPair, p, add_zero]

end Zitter.SelfField
