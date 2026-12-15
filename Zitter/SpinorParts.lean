/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialMomentum

/-!
# Spatial integration by parts for magnetic momenta

A real connection cancels between the two terms, even with a fixed
matrix inserted. Only the first column needs compact support on
the spatial slice.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {φ : Spinor} {t : ℝ}

theorem slice_partial {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Spacetime → G} (h : Differentiable ℝ f) (t : ℝ) (x : Space) (i : Fin 3) :
    fderiv ℝ (fun y => f (slice t y)) x (Pi.single i 1) = firstD f i.succ (slice t x) := by
  have d : DifferentiableAt ℝ (fun y => f (slice t y)) x :=
    (h _).comp x (differentiable_slice t x)
  have l : HasDerivAt (fun r : ℝ => x + r • (Pi.single i 1 : Space)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i (1:ℝ) : Space)).const_add x
  have w := d.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) l (by simp)
  simp only [Function.comp_def, slice_add_smul] at w
  exact w.unique (first_line h _ _)

theorem kinetic_compact (hψ : Differentiable ℝ ψ)
    (cp : HasCompactSupport (fun x => ψ (slice t x))) (q : ℝ) (a : Pot) (i : Fin 3) :
    HasCompactSupport (fun x => kineticColumn q a ψ i.succ (slice t x)) := by
  have dp := cp.fderiv_apply ℝ (Pi.single i 1)
  rw [hasCompactSupport_iff_eventuallyEq] at dp cp ⊢
  filter_upwards [dp, cp] with x hx hy
  change ψ (slice t x) = 0 at hy
  change fderiv ℝ (fun y => ψ (slice t y)) x (Pi.single i 1) = 0 at hx
  rw [slice_partial hψ t] at hx
  simp [kineticColumn, hx, hy]

theorem pair_matrix_continuous (R : M) :
    Continuous (fun z : Col × Col => columnPair z.1 (R.mulVec z.2)) := by
  unfold columnPair Matrix.mulVec dotProduct
  fun_prop

theorem pair_matrix_integrable {f g : Space → Col} (hf : Continuous f) (hg : Continuous g)
    (cp : HasCompactSupport f) (R : M) :
    Integrable (fun x => columnPair (f x) (R.mulVec (g x))) := by
  apply ((pair_matrix_continuous R).comp (hf.prodMk hg)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro cp
  intro x hx
  have e : f x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
  simp [columnPair, e]

private theorem flux_smooth (R : M) :
    ContDiff ℝ 1 (fun z : Col × Col => columnPair z.1 (R.mulVec z.2)) := by
  apply Complex.reCLM.contDiff.comp (f := fun z : Col × Col => star z.1 ⬝ᵥ R.mulVec z.2)
  unfold Matrix.mulVec dotProduct
  have hs (k : Fin 4) : ContDiff ℝ 1 (fun z : Col × Col => star z.1 k) :=
    Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ (fun _ => ℂ) k).comp contDiff_fst)
  fun_prop

private theorem covariant_product (R : M) (u v d e : Col) (b : ℝ) :
    (star d ⬝ᵥ ((-Complex.I) • R).mulVec v + star u ⬝ᵥ ((-Complex.I) • R).mulVec e).re =
      columnPair (Complex.I • d - b • u) (R.mulVec v) -
      columnPair u (R.mulVec (Complex.I • e - b • v)) := by
  simp only [columnPair, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub,
    star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    Complex.real_smul, smul_eq_mul, star_trivial, Complex.star_def, Complex.conj_I,
    ← Complex.sub_re]
  congr 1
  ring

private theorem spatial_pd_zero {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (cp : HasCompactSupport f) (i : Fin 3) : (∫ x, pd f i x) = 0 := by
  have hi : Integrable (pd f i) := (continuous_pd hf i).integrable_of_hasCompactSupport
    (hasCompactSupport_pd cp i)
  have hj : Integrable f := hf.continuous.integrable_of_hasCompactSupport cp
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1:ℝ)) (g := f) (v := Pi.single i 1) (by simp)
    (by simp only [one_mul]; exact hi) (by simpa using hj)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hf.differentiable one_ne_zero _)
  simpa [pd] using h


theorem kinetic_continuous (ha : Continuous a) (hψ : ContDiff ℝ 1 ψ) (q : ℝ) (i : Fin 4) :
    Continuous (kineticColumn q a ψ i) := by
  have d : Continuous (firstD ψ i) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((continuous_const (y := Complex.I)).smul d).sub
    (((continuous_const (y := q * η i)).mul ((continuous_apply i).comp ha)).smul hψ.continuous)

/-- Integration by parts for a covariant momentum. R can be any
constant matrix. The potential is real and need not be compact. -/
theorem kinetic_parts (ha : Continuous a) (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ 1 φ)
    (cp : HasCompactSupport (fun x => ψ (slice t x))) (q : ℝ) (i : Fin 3) (R : M) :
    (∫ x, columnPair (kineticColumn q a ψ i.succ (slice t x)) (R.mulVec (φ (slice t x)))) =
      ∫ x, columnPair (ψ (slice t x)) (R.mulVec (kineticColumn q a φ i.succ (slice t x))) := by
  let S := (-Complex.I) • R
  let F := fun z => columnPair (ψ z) (S.mulVec (φ z))
  have hs := (flux_smooth S).comp (hψ.prodMk hφ)
  simp only [Function.comp_def] at hs
  change ContDiff ℝ 1 F at hs
  have hc : HasCompactSupport (fun x => F (slice t x)) := by
    apply HasCompactSupport.intro cp
    intro x hx
    have h : ψ (slice t x) = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
    simp [F, h, columnPair]
  have div (x : Space) : pd (fun y => F (slice t y)) i x =
      columnPair (kineticColumn q a ψ i.succ (slice t x)) (R.mulVec (φ (slice t x))) -
      columnPair (ψ (slice t x)) (R.mulVec (kineticColumn q a φ i.succ (slice t x))) := by
    rw [pd_slice (hs.differentiable one_ne_zero), kineticColumn, kineticColumn,
      ← covariant_product]
    have h := inner_line (first_line (hψ.differentiable one_ne_zero) (slice t x) i.succ)
      (mulVec_line S (first_line (hφ.differentiable one_ne_zero) (slice t x) i.succ))
    simp only [zero_smul, add_zero] at h
    exact (first_line (hs.differentiable one_ne_zero) (slice t x) i.succ).unique h
  have c := (smooth_slice t).continuous
  have l := pair_matrix_integrable ((kinetic_continuous ha hψ q i.succ).comp c)
    (hφ.continuous.comp c) (kinetic_compact (hψ.differentiable one_ne_zero) cp q a i) R
  have r := pair_matrix_integrable (hψ.continuous.comp c)
    ((kinetic_continuous ha hφ q i.succ).comp c) cp R
  have z := spatial_pd_zero (hs.comp (smooth_slice t)) hc i
  simp only [Function.comp_def, div] at z
  apply sub_eq_zero.mp
  erw [← integral_sub l r]
  exact z

end Zitter.SelfField
