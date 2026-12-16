/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialLaplacian

/-!
# Removing compact cutoffs from second derivative tests

For a test and its first two pure derivatives in L¹, pairing
the Laplacian of a truncated test with a bounded continuous field
is continuous in the inverse cutoff radius, including at zero.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g h w : Space → ℝ} {a b s t C : ℝ} {x y : Space} {i j : Fin 3}

private theorem pd_addition (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (k : Fin 3) (x : Space) :
    pd (fun y => f y + g y) k x = pd f k x + pd g k x := by
  rw [pd,fderiv_fun_add (hf x) (hg x)]
  rfl

theorem pd_second_product (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (k : Fin 3) (x : Space) :
    pd (pd (fun z => f z * g z) k) k x = f x * pd (pd g k) k x +
      2 * pd f k x * pd g k x + pd (pd f k) k x * g x := by
  have a := hf.differentiable (by decide)
  have b := hg.differentiable (by decide)
  have c := (pd_smooth hf k).differentiable one_ne_zero
  have d := (pd_smooth hg k).differentiable one_ne_zero
  rw [funext (pd_product a b k),pd_addition (f := fun z => f z * pd g k z)
    (g := fun z => g z * pd f k z) (a.mul d) (b.mul c),
    pd_product a d,pd_product b c]
  ring

private theorem cutoff_pair (hw : Continuous w) (hc : HasCompactSupport w)
    (hi : Integrable g) :
    (∀ r : ℝ, Integrable (fun z => w (r • z) * g z)) ∧
      Continuous (fun r : ℝ => ∫ z, w (r • z) * g z) := by
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuous hw
  have c (r : ℝ) := hw.comp (continuous_const_smul r)
  refine ⟨fun r => hi.bdd_mul (c r).aestronglyMeasurable (Eventually.of_forall fun _ => hb _),
    continuous_of_dominated (fun r => (c r).aestronglyMeasurable.mul hi.aestronglyMeasurable)
      ?_ (hi.norm.const_mul b) ?_⟩
  · intro r
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  filter_upwards with z
  exact (hw.comp (by fun_prop : Continuous fun r : ℝ => r • z)).mul continuous_const

theorem cutoff_second_test (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w)
    (hf : ContDiff ℝ 2 f) (hi : Integrable f)
    (k : Fin 3) (hi₁ : Integrable (pd f k)) (hi₂ : Integrable (pd (pd f k) k))
    (hg : Continuous g) (hb : ∀ z, ‖g z‖ ≤ C) :
    let a := fun (r : ℝ) (z : Space) => pd (pd (fun y => w (r • y) * f y) k) k z * g z
    (∀ r, Integrable (a r)) ∧ Continuous (fun r => ∫ z, a r z) := by
  intro a
  let u (z) := pd (pd f k) k z * g z
  let v (z) := pd f k z * g z
  let h (z) := f z * g z
  have p : ∀ᵐ z, ‖g z‖ ≤ C := Eventually.of_forall hb
  have b : AEStronglyMeasurable g volume := hg.aestronglyMeasurable
  have h₀ := cutoff_pair hw.continuous hc (hi₂.mul_bdd b p)
  have z := hasCompactSupport_pd hc k
  have h₁ := cutoff_pair (pd_smooth hw k).continuous z (hi₁.mul_bdd b p)
  have h₂ := cutoff_pair (continuous_pd (pd_smooth hw k) k) (hasCompactSupport_pd z k)
    (hi.mul_bdd b p)
  have e (r : ℝ) (y : Space) : a r y =
      w (r • y) * u y + 2 * r * (pd w k (r • y) * v y) +
        r ^ 2 * (pd (pd w k) k (r • y) * h y) := by
    have cr : ContDiff ℝ 2 (fun x => w (r • x)) :=
      hw.comp (by fun_prop : ContDiff ℝ 2 (fun x : Space => r • x))
    have q {g : Space → ℝ} (h : ContDiff ℝ 1 g) :
        pd (fun x => g (r • x)) k = fun x => r * pd g k (r • x) := by
      funext x
      simpa only [sub_zero] using scaled_pd h r 0 x k
    have d : Differentiable ℝ (fun x => pd w k (r • x)) :=
      ((pd_smooth hw k).differentiable one_ne_zero).comp
        (by fun_prop : Differentiable ℝ fun x : Space => r • x)
    unfold a u v h
    rw [pd_second_product cr hf, q (hw.of_le (by decide)),pd_scalar d, q (pd_smooth hw k)]
    ring
  have summable (r : ℝ) : Integrable (fun y => w (r • y) * u y +
      2 * r * (pd w k (r • y) * v y)) := (h₀.1 r).add ((h₁.1 r).const_mul _)
  constructor
  · intro r
    rw [funext (e r)]
    exact (summable r).add ((h₂.1 r).const_mul _)
  have eq (r : ℝ) : (∫ z, a r z) =
      (∫ z, w (r • z) * u z) + 2 * r * (∫ z, pd w k (r • z) * v z) +
        r ^ 2 * (∫ z, pd (pd w k) k (r • z) * h z) := by
    rw [funext (e r), integral_add (summable r) ((h₂.1 r).const_mul (r^2))]
    rw [integral_add (h₀.1 r) ((h₁.1 r).const_mul (2*r))]
    simp only [integral_const_mul,u,v,h]
  simp_rw [eq]
  exact (h₀.2.add (((continuous_const (y := (2:ℝ))).mul continuous_id).mul h₁.2)).add
    ((continuous_id.pow 2).mul h₂.2)

theorem cutoff_laplacian_continuous (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w)
    (hf : ContDiff ℝ 2 f) (hi : Integrable f)
    (hd : ∀ k, Integrable (pd f k) ∧ Integrable (pd (pd f k) k))
    (hg : Continuous g) (hb : ∀ z, ‖g z‖ ≤ C) :
    Continuous (fun r : ℝ => ∫ z, spatialLaplacian (fun y => w (r • y) * f y) z * g z) := by
  have h (k) := cutoff_second_test hw hc hf hi k (hd k).1 (hd k).2 hg hb
  simp only [spatialLaplacian,Finset.sum_mul,integral_finsetSum _ fun i _ => (h i).1 _]
  exact continuous_finsetSum _ fun k _ => (h k).2

end Zitter.SelfField
