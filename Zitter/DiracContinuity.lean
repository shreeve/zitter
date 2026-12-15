/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.KineticVariance

/-!
# Local continuity from the minimally coupled column equation

Take the imaginary part of the contraction against the wave. Neither
Maxwell's equations nor a falloff assumption is needed for continuity
or for transport tested on a compact region.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

theorem real_quadratic (M : CorrelationCircle.M) (u : Col)
    (adj : star (M.mulVec u) ⬝ᵥ u = star u ⬝ᵥ M.mulVec u) :
    (star u ⬝ᵥ M.mulVec u).im = 0 := by
  rw [Matrix.star_dotProduct] at adj
  have h := congrArg Complex.im adj
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

theorem current_pair (i : Fin 4) (u d : Col) (b : ℝ) :
    (star u ⬝ᵥ (currentMatrix i).mulVec (Complex.I • d - b • u)).im =
    columnPair u ((currentMatrix i).mulVec d) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, Complex.sub_im, Complex.smul_im,
    real_quadratic _ _ (alpha_adjoint i u u), smul_zero, sub_zero]
  simp [columnPair]

private theorem current_div (eq : DiracMatrixA m 1 q a ψ) (hψ : Differentiable ℝ ψ)
    (x : Spacetime) :
    ∑ i, 2 * columnPair (ψ x) ((currentMatrix i).mulVec (firstD ψ i x)) = 0 := by
  have h := congrArg (fun v : Col => (star (ψ x) ⬝ᵥ v).im) (contracted_equation eq hψ x)
  simp only [dotProduct_sum, Complex.im_sum, kineticColumn, current_pair, dotProduct_smul,
    Complex.smul_im, real_quadratic _ _ (beta_adjoint (ψ x) (ψ x)), smul_zero] at h
  rw [← Finset.mul_sum, h, mul_zero]

theorem current_line (hψ : Differentiable ℝ ψ) (x : Spacetime) (i j : Fin 4) :
    HasDerivAt (fun s : ℝ => waveCurrent (ψ (x + s • basis j)) i)
      (2 * columnPair (ψ x) ((currentMatrix i).mulVec (firstD ψ j x))) 0 := by
  have h := first_line hψ x j
  have w := inner_line h (mulVec_line (currentMatrix i) h)
  have s := columnPair_swap (firstD ψ j x) ((currentMatrix i).mulVec (ψ x))
  unfold columnPair at s
  rw [alpha_adjoint] at s
  simp only [zero_smul, add_zero, Complex.add_re, s, ← two_mul, current_entry] at w
  exact w

theorem smooth_current_order (n : WithTop ℕ∞) (i : Fin 4) :
    ContDiff ℝ n (fun v : Col => waveCurrent v i) := by
  simp only [← current_entry]
  apply Complex.reCLM.contDiff.comp (f := fun v : Col => star v ⬝ᵥ (currentMatrix i).mulVec v)
  unfold Matrix.mulVec dotProduct
  have hs (k : Fin 4) : ContDiff ℝ n (fun v : Col => star v k) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) k)
  fun_prop

theorem smooth_current (i : Fin 4) : ContDiff ℝ 1 (fun v : Col => waveCurrent v i) :=
  smooth_current_order 1 i

theorem current_derivative (hψ : ContDiff ℝ 1 ψ) (x : Spacetime) (i j : Fin 4) :
    firstD (fun y => waveCurrent (ψ y) i) j x =
      2 * columnPair (ψ x) ((currentMatrix i).mulVec (firstD ψ j x)) :=
  (first_line (((smooth_current i).comp hψ).differentiable one_ne_zero) x j).unique
    (current_line (hψ.differentiable one_ne_zero) x i j)

theorem current_divergence (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (x : Spacetime) : ∑ i, firstD (fun y => waveCurrent (ψ y) i) i x = 0 := by
  simp_rw [current_derivative hψ]
  exact current_div eq (hψ.differentiable one_ne_zero) x

/-- The time derivative of a conserved four-current has zero divergence.
Mixed derivatives commute for C² waves. -/
theorem current_acceleration (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (x : Spacetime) : ∑ i, firstD (firstD (fun y => waveCurrent (ψ y) i) 0) i x = 0 := by
  let j (i : Fin 4) (y : Spacetime) := waveCurrent (ψ y) i
  have c (i) : ContDiff ℝ 2 (j i) := (smooth_current_order 2 i).comp hψ
  have d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => second_line (c i) x 0 i
  have e (y) : ∑ i, firstD (j i) i y = 0 := current_divergence eq (hψ.of_le (by decide)) y
  simp only [e] at d
  have f := d.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) f
  rw [second_swap (c i)]
  exact (first_line ((smooth_partial (c i) 0).differentiable one_ne_zero) x i).unique
    (second_line (c i) x i 0)

private theorem slice_product : ContDiff ℝ 1 (fun z : ℝ × Space => slice z.1 z.2) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact (contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 3)).comp contDiff_snd
  · exact (contDiff_apply ℝ (fun _ => ℝ) (1 : Fin 3)).comp contDiff_snd
  · exact (contDiff_apply ℝ (fun _ => ℝ) (2 : Fin 3)).comp contDiff_snd

theorem smooth_profile (hψ : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (profile ψ) :=
  hψ.comp slice_product

/-- Ordinary continuity equation on a time slice, from Dirac alone. -/
theorem dirac_continuity (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (t : ℝ) (x : Space) :
    dt (fun u y => waveCurrent (profile ψ (u, y)) 0) t x +
      ∑ i : Fin 3, pd (fun y => waveCurrent (profile ψ (t, y)) i.succ) i x = 0 := by
  have d := hψ.differentiable one_ne_zero
  have loc : Localized univ (fun u y => waveCurrent (profile ψ (u, y)) 0) :=
    ⟨(smooth_current _).comp (smooth_profile hψ), fun _ y h => absurd (mem_univ y) h⟩
  have ht := (loc.hasDerivAt t x).comp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).const_add t) (by simp)
  have he (r : ℝ) : slice (t+r) x = slice t x + r • basis 0 := by
    ext i
    fin_cases i <;> simp [slice, basis]
  simp only [Function.comp_def, profile, he, mul_one] at ht
  have p (i : Fin 3) : pd (fun y => waveCurrent (profile ψ (t, y)) i.succ) i x =
      2 * columnPair (ψ (slice t x))
        ((currentMatrix i.succ).mulVec (firstD ψ i.succ (slice t x))) := by
    have c : Differentiable ℝ (fun z => waveCurrent (ψ z) i.succ) :=
      ((smooth_current _).comp hψ).differentiable one_ne_zero
    unfold profile
    rw [pd_slice c]
    exact (first_line c (slice t x) i.succ).unique (current_line d _ _ _)
  simp_rw [p]
  unfold profile
  rw [ht.unique (current_line d _ _ _)]
  have h := current_div eq d (slice t x)
  rw [Fin.sum_univ_succ] at h
  exact h

/-- Change of charge under a compact spatial test. No assumption
on integrability at spatial infinity is needed. -/
theorem charge_transport (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (hp : 0 ≤ P) {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ x, f x * waveCurrent (profile ψ (P, x)) 0) -
      (∫ x, f x * waveCurrent (profile ψ (0, x)) 0) =
    ∫ t in Ioc 0 P, ∑ i : Fin 3, ∫ x, pd f i x * waveCurrent (profile ψ (t, x)) i.succ := by
  let ρ (t : ℝ) (x : Space) := waveCurrent (profile ψ (t, x)) 0
  let j (i : Fin 3) (t : ℝ) (x : Space) := waveCurrent (profile ψ (t, x)) i.succ
  have reg : Localized univ ρ := ⟨(smooth_current _).comp (smooth_profile hψ),
    fun _ x h => absurd (mem_univ x) h⟩
  have loc : Localized (tsupport f) (fun t x => f x * ρ t x) :=
    ⟨(hf.comp contDiff_snd).mul reg.smooth, fun _ x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]⟩
  have w := (of_compact loc hc).window hp (fun _ => 1) continuous_const (R := 1) (by simp)
  simp only [one_mul] at w
  rw [← w]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  have e (x) : dt (fun s y => f y * ρ s y) t x = f x * dt ρ t x :=
    loc.dt_eq ((reg.hasDerivAt t x).const_mul (f x))
  have sm (i) : ContDiff ℝ 1 (j i t) :=
    (smooth_current i.succ).comp (hψ.comp (smooth_slice t))
  have h (x) : ∑ i, pd (j i t) i x = -dt ρ t x := by
    exact eq_neg_of_add_eq_zero_right (dirac_continuity eq hψ t x)
  have g := test_divergence sm hf hc h
  simp only [mul_neg, integral_neg, neg_inj] at g
  simp_rw [e]
  exact g

end Zitter.SelfField
