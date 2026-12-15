/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RotatingRatio
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Uniqueness of a track projected to the field lines

At a critical point of the rational function the first
derivative of its composition with any differentiable
track vanishes. The phase has nonzero derivative. This
makes the complex inverse function theorem available at
every visited point, including in the second chart.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

open Polynomial
variable {k n : ℕ} {p p' : Polynomial ℂ} {x y : Spacetime} {z ε : ℂ}
variable {γ δ : ℝ → Spacetime} {m r s u t T : ℝ}

theorem hopfForm_local_chart (hp : p.natDegree ≤ k) (hq : p'.natDegree ≤ k)
    (x : Spacetime) :
    ∃ (A B : Spacetime → ℂ) (P Q : Polynomial ℂ),
      Differentiable ℝ A ∧ Differentiable ℝ B ∧
      (∀ y, hopfLabel x = hopfLabel y → A y ≠ 0) ∧
      (∀ y w, A y ≠ 0 → A w ≠ 0 →
        (hopfLabel y = hopfLabel w ↔ B y / A y = B w / A w)) ∧
      ∀ y, A y ≠ 0 →
        hopfForm k p y = A y ^ k * P.eval (B y / A y) ∧
        hopfForm k p' y = A y ^ k * Q.eval (B y / A y) := by
  have u := hopfU_smooth.differentiable (by decide)
  have v := hopfV_smooth.differentiable (by decide)
  by_cases h : hopfU x = 0
  · refine ⟨hopfV,hopfU,reflect k p,reflect k p',v,u,fun y e => ?_,fun y w a b => ?_,
      fun _ a => ⟨hopfForm_reflect hp a,hopfForm_reflect hq a⟩⟩
    · obtain ⟨z,_,_,j⟩ := hopfLabel_phase.mp e
      exact right_ne_zero_of_mul (j ▸ hopf_axis_ne h)
    rw [hopfLabel_det,div_eq_div_iff a b,mul_comm (hopfU y),mul_comm (hopfU w),eq_comm]
  refine ⟨hopfU,hopfV,p,p',u,v,fun y e => ?_,fun y w a b => ?_,
    fun _ a => ⟨hopfForm_apply hp a,hopfForm_apply hq a⟩⟩
  · obtain ⟨z,_,j,_⟩ := hopfLabel_phase.mp e
    exact right_ne_zero_of_mul (j ▸ h)
  rw [hopfLabel_det,div_eq_div_iff a b]

private theorem lift_unique_near {A B G : ℝ → ℂ} {F : ℂ → ℂ}
    (h : A s = B s) (a : DifferentiableAt ℝ A s) (b : ContinuousAt B s)
    (f : AnalyticAt ℂ F (A s)) (g : HasDerivAt G z s) (hz : z ≠ 0)
    (e : ∀ᶠ t in 𝓝 s, F (A t) = G t ∧ F (B t) = G t) :
    ∀ᶠ t in 𝓝 s, A t = B t := by
  have d := f.hasStrictDerivAt.hasDerivAt.comp s a.hasDerivAt
  have w := g.unique (d.congr_of_eventuallyEq (e.mono fun _ k => k.1.symm))
  have n : deriv F (A s) ≠ 0 := left_ne_zero_of_mul (w ▸ hz)
  have inv := f.hasStrictDerivAt.eventually_left_inverse n
  have b' : Tendsto B (𝓝 s) (𝓝 (A s)) := by rw [h]; exact b
  filter_upwards [a.continuousAt.tendsto.eventually inv,b'.eventually inv,e] with t u v p
  rw [← u,← v,p.1,p.2]

private theorem local_eval {A B : Spacetime → ℂ}
    {P Q : Polynomial ℂ} (h : A x ≠ 0) (nz : hopfForm k p x ≠ 0)
    (c : hopfForm k p x = A x ^ k * P.eval (B x / A x) ∧
        hopfForm k p' x = A x ^ k * Q.eval (B x / A x)) :
    P.eval (B x / A x) ≠ 0 ∧
      Q.eval (B x / A x) / P.eval (B x / A x) = hopfForm k p' x / hopfForm k p x := by
  rw [c.1] at nz
  rw [c.2,c.1,mul_div_mul_left _ _ (pow_ne_zero _ h)]
  exact ⟨right_ne_zero_of_mul nz,rfl⟩

theorem projective_local_unique (hp : p.natDegree ≤ k) (hq : p'.natDegree ≤ k)
    (d : Differentiable ℝ γ) (d' : Differentiable ℝ δ)
    {G : ℝ → ℂ}
    (u : ∀ t, hopfForm k p (γ t) ≠ 0 ∧ hopfForm k p' (γ t) / hopfForm k p (γ t) = G t)
    (v : ∀ t, hopfForm k p (δ t) ≠ 0 ∧ hopfForm k p' (δ t) / hopfForm k p (δ t) = G t)
    (g : HasDerivAt G z s) (hz : z ≠ 0)
    (h : hopfLabel (γ s) = hopfLabel (δ s)) :
    ∀ᶠ t in 𝓝 s, hopfLabel (γ t) = hopfLabel (δ t) := by
  obtain ⟨A,B,P,Q,a,b,c,e,y⟩ := hopfForm_local_chart hp hq (γ s)
  have i := c _ rfl
  have j := c _ h
  let f := fun w => B w / A w
  let F := fun w => Q.eval w / P.eval w
  have k : P.eval (f (γ s)) ≠ 0 := (local_eval i (u s).1 (y _ i)).1
  have p : AnalyticAt ℂ F (f (γ s)) :=
    (analyticAt_id.aeval_polynomial Q).div (analyticAt_id.aeval_polynomial P) k
  have diff (x) (h : A x ≠ 0) : DifferentiableAt ℝ f x := by
    simp only [f,div_eq_mul_inv]
    exact (b x).mul ((a x).inv h)
  have t : DifferentiableAt ℝ (f ∘ γ) s := (diff _ i).comp s (d s)
  have w : DifferentiableAt ℝ (f ∘ δ) s := (diff _ j).comp s (d' s)
  have both : ∀ᶠ t in 𝓝 s, A (γ t) ≠ 0 ∧ A (δ t) ≠ 0 :=
    (((a.comp d) s).continuousAt.eventually_ne i).and
      (((a.comp d') s).continuousAt.eventually_ne j)
  have same : (f ∘ γ) s = (f ∘ δ) s := (e _ _ i j).mp h
  have eq : ∀ᶠ t in 𝓝 s, F ((f ∘ γ) t) = G t ∧ F ((f ∘ δ) t) = G t := by
    refine both.mono fun t r => ?_
    exact ⟨(local_eval r.1 (u t).1 (y _ r.1)).2.trans (u t).2,
      (local_eval r.2 (v t).1 (y _ r.2)).2.trans (v t).2⟩
  filter_upwards [both,lift_unique_near same t w.continuousAt p g hz eq] with r l o
  exact (e _ _ l.1 l.2).mpr o

theorem projective_global_unique (hp : p.natDegree ≤ k) (hq : p'.natDegree ≤ k)
    (d : Differentiable ℝ γ) (d' : Differentiable ℝ δ)
    {G : ℝ → ℂ}
    (u : ∀ t, hopfForm k p (γ t) ≠ 0 ∧ hopfForm k p' (γ t) / hopfForm k p (γ t) = G t)
    (v : ∀ t, hopfForm k p (δ t) ≠ 0 ∧ hopfForm k p' (δ t) / hopfForm k p (δ t) = G t)
    (g : ∀ t, ∃ z : ℂ, z ≠ 0 ∧ HasDerivAt G z t)
    (h : hopfLabel (γ s) = hopfLabel (δ s)) :
    ∀ t, hopfLabel (γ t) = hopfLabel (δ t) := by
  let S := {t | hopfLabel (γ t) = hopfLabel (δ t)}
  have closed : IsClosed S := by
    simp only [S,hopfLabel_det]
    have a := hopfU_smooth.continuous
    have b := hopfV_smooth.continuous
    exact isClosed_eq ((b.comp d.continuous).mul (a.comp d'.continuous))
      ((b.comp d'.continuous).mul (a.comp d.continuous))
  have op : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht => by
    obtain ⟨z,hz,w⟩ := g t
    exact projective_local_unique hp hq d d' u v w hz ht
  have all : S = univ := IsClopen.eq_univ ⟨closed,op⟩ ⟨s,h⟩
  intro t
  change t ∈ S
  rw [all]
  exact mem_univ _

end Zitter.SelfField
