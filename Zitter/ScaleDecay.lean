/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScaleStress

/-!
# Covariance of the decay assumptions

The volume of a four-dimensional slab transforms differently from
a time slice. Rescale the time interval as well as the spatial
coordinates. The hypotheses used for the virial theorem survive.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {r c : ℝ}

/-- The Jacobian for a spacetime slab leaves one power of r for a
density of degree five, such as the squared spatial Dirac action. -/
theorem dilate_slab {f g : ℝ × Space → ℝ} (hr : 0 < r) (hc : c ≠ 0)
    (h : ∀ z, g z = r ^ 4 * c * f (r • z)) (P : ℝ) :
    (Integrable g (slab P) ↔ Integrable f (slab (r*P))) ∧
    (∫ z, g z ∂slab P) = c * ∫ z, f z ∂slab (r*P) := by
  have : (volume : Measure (ℝ × Space)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let S (t : ℝ) : Set (ℝ × Space) := Ioc 0 t ×ˢ univ
  have me (t : ℝ) : MeasurableSet (S t) := measurableSet_Ioc.prod MeasurableSet.univ
  have eq (t : ℝ) : slab t = volume.restrict (S t) := by
    rw [slab, Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  have sw : (S P).indicator g =
      fun z => r ^ 4 * c * (S (r*P)).indicator f (r • z) := by
    funext z
    have e : r • z ∈ S (r*P) ↔ z ∈ S P := by
      simp only [S, mem_prod, mem_Ioc, mem_univ, and_true, Prod.smul_fst, smul_eq_mul,
        mul_le_mul_iff_right₀ hr, mul_pos_iff_of_pos_left hr]
    simp [indicator, e, h, mul_ite]
  rw [eq, eq]
  constructor
  · change IntegrableOn g (S P) ↔ IntegrableOn f (S (r*P))
    rw [← integrable_indicator_iff (me P), ← integrable_indicator_iff (me (r*P)), sw,
      integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (mul_ne_zero
        (pow_ne_zero 4 hr.ne') hc)), integrable_comp_smul_iff volume _ hr.ne']
  rw [← integral_indicator (me P), ← integral_indicator (me (r*P)), sw, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume _ r (hR := hr.le), Module.finrank_prod,
    Module.finrank_self, Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
  norm_num
  field_simp

private theorem scale_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (h : Differentiable ℝ f) (c r : ℝ) (x v : E) :
    fderiv ℝ (fun y => c * f (r • y)) x v = (c*r) * fderiv ℝ f (r • x) v := by
  have a := (((h (r • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)).const_mul c)
  change fderiv ℝ (fun y => c * (f ∘ HSMul.hSMul r) y) x v = _
  rw [a.fderiv]
  simp [mul_assoc]

/-- Rescale both the stress and its derivatives. No uniform-in-time
bound is implicit in the definition of Decaying. -/
theorem Decaying.dilate {F : ℝ → Space → ℝ} (hd : Decaying F) (hr : 0 < r) :
    Decaying (fun t x => r^4 * F (r*t) (r • x)) := by
  have reg : Localized univ F := ⟨hd.smooth, fun _ x hx => absurd (mem_univ x) hx⟩
  refine ⟨?_, fun t => ((hd.space _).comp_smul hr.ne').const_mul _, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (hd.smooth.comp (contDiff_id.const_smul r))
  · intro t i
    have g (x : Space) : pd (fun y => r^4 * F (r*t) (r • y)) i x =
        (r^4*r) * pd (F (r*t)) i (r • x) :=
      scale_gradient ((reg.slice (r*t)).differentiable one_ne_zero) _ _ _ _
    rw [funext g]
    exact ((hd.gradient _ _).comp_smul hr.ne').const_mul _
  · intro P hp
    apply (dilate_slab (f := fun z => F z.1 z.2) hr one_ne_zero _ P).1.mpr
    · exact hd.bulk _ (mul_nonneg hr.le hp)
    intro z
    rw [mul_one]
    rfl
  · intro P hp
    apply (dilate_slab (f := fun z => dt F z.1 z.2) hr hr.ne' _ P).1.mpr
    · exact hd.time _ (mul_nonneg hr.le hp)
    intro z
    exact scale_gradient (hd.smooth.differentiable one_ne_zero) (r^4) r z (1, 0)

theorem dilate_decay (ha : Differentiable ℝ a) (hψ : Differentiable ℝ ψ)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hr : 0 < r) (i j : Fin 4) :
    Decaying (totalStress q (dilatePotential r a) (dilateWave r ψ) i j) := by
  rw [show totalStress q (dilatePotential r a) (dilateWave r ψ) i j =
    (fun t x => r^4 * totalStress q a ψ i j (r*t) (r • x)) from
      funext fun t => funext fun x => dilate_stress ha hψ hr _ t x i j]
  exact (hd i j).dilate hr

end Zitter.SelfField
