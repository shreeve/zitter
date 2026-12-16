/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialMean

/-!
# Translating a bounded field against an integrable current

Keep the order of the two factors fixed. The shifted one needs
only a bound. The integrable one may change sign and need not
have any moments.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g h w : Space → ℝ} {a b s t C : ℝ} {x y : Space} {i j : Fin 3}
variable {V J : Fin 3 → Space → ℝ}

/-- Cross-correlation with the second field displaced by z.
Used with an integrable first factor and a bounded second one. -/
def spatialCorrelation (f g : Space → ℝ) (z : Space) := ∫ x, f x * g (x+z)

theorem correlation_constant (f : Space → ℝ) (c : ℝ) (z : Space) :
    spatialCorrelation f (fun _ => c) z = (∫ x, f x) * c := integral_mul_const _ _

theorem correlation_nonzero (hf : Continuous f) (hi : Integrable f)
    (hp : ∀ z, 0 ≤ f z) (hx : f x ≠ 0) (z : Space) :
    spatialCorrelation f (fun _ => 0) z = 0 ∧ 0 < spatialCorrelation f (fun _ => 1) z := by
  rw [correlation_constant,correlation_constant,mul_zero,mul_one]
  exact ⟨rfl,integral_pos_of_integrable_nonneg_ne_zero hf hi hp hx⟩

theorem spatialCorrelation_bounded (hi : Integrable f) (hg : Continuous g)
    (hb : ∀ z, ‖g z‖ ≤ C) :
    Continuous (spatialCorrelation f g) ∧
    ∀ z, ‖spatialCorrelation f g z‖ ≤ ∫ x, ‖f x‖ * C := by
  have k (z : Space) : ∀ᵐ x, ‖f x * g (x+z)‖ ≤ ‖f x‖ * C := by
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have v := hi.norm.mul_const C
  refine ⟨continuous_of_dominated (fun z => hi.aestronglyMeasurable.mul
    (hg.comp (continuous_id.add continuous_const)).aestronglyMeasurable) k v ?_,
    fun z => norm_integral_le_of_norm_le v (k z)⟩
  filter_upwards with x
  exact continuous_const.mul (hg.comp (continuous_const.add continuous_id))

/-- Move a test across the translation. The last expression
contains the derivative on the test when w is a derivative. -/
theorem spatialCorrelation_test (hi : Integrable f) (hw : Integrable w)
    (hg : Continuous g) (hb : ∀ z, ‖g z‖ ≤ C) :
    (∫ z, w z * spatialCorrelation f g z) =
      ∫ x, f x * (∫ y, w (y-x) * g y) := by
  have k : Integrable (fun p : Space × Space => (w p.1 * f p.2) * g (p.2+p.1))
      (volume.prod volume) :=
    (hw.mul_prod hi).mul_bdd (hg.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun _ => hb _)
  have e := integral_integral_swap (f := fun z x => w z * f x * g (x+z)) k
  have t (x) : (∫ z, w z * f x * g (x+z)) = f x * (∫ y, w (y-x) * g y) := by
    rw [← integral_add_left_eq_self (fun y => w (y-x) * g y) x,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [add_sub_cancel_left]
    ring
  simp only [t] at e
  simpa only [spatialCorrelation,mul_assoc,integral_const_mul] using e

/-- An equivalent pairing that puts the original current against
the translated test. The outer field is only bounded. -/
theorem spatialCorrelation_swap (hi : Integrable f) (hw : Integrable w)
    (hg : Continuous g) (hb : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun y => (∫ x, f x * w (y-x)) * g y) ∧
    (∫ z, w z * spatialCorrelation f g z) =
      ∫ y, (∫ x, f x * w (y-x)) * g y := by
  have k : Integrable (fun p : Space × Space => f p.1 * w (p.2-p.1) * g p.2)
      (volume.prod volume) :=
    ((measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
      (hi.mul_prod hw)).mul_bdd (hg.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun _ => hb _)
  have e := integral_integral_swap (f := fun x y => f x * w (y-x) * g y) k
  rw [spatialCorrelation_test hi hw hg hb]
  constructor
  · simp only [← integral_mul_const]
    exact k.integral_prod_right
  simp only [← integral_mul_const]
  rw [← e]
  simp only [mul_assoc,integral_const_mul]


theorem spatialCorrelation_test_integrable (hi : Integrable f) (hw : Integrable w)
    (hg : Continuous g) (hb : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun x => f x * ∫ y, w (y-x) * g y) := by
  have k : Integrable (fun p : Space × Space => f p.1 * (w (p.2-p.1) * g p.2))
      (volume.prod volume) := by
    simp only [← mul_assoc]
    exact ((measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
      (hi.mul_prod hw)).mul_bdd (hg.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun _ => hb _)
  simp only [← integral_const_mul]
  exact k.integral_prod_left

/-- Moving a derivative across a translated test. -/
theorem translated_divergence (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (div : ∀ x, ∑ i, pd (J i) i x = 0)
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (y : Space) :
    ∑ i, ∫ x, J i x * pd w i (y-x) = 0 := by
  let U := fun x : Space => w (y-x)
  have c : ContDiff ℝ 1 U := hw.comp (by fun_prop : ContDiff ℝ 1 (fun x : Space => y-x))
  have cp : HasCompactSupport U := hc.comp_homeomorph (Homeomorph.subLeft y)
  have e (i : Fin 3) (x : Space) : pd U i x = -pd w i (y-x) := by
    have v := (hw.differentiable one_ne_zero (y-x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub y)
    unfold pd U
    erw [v.fderiv]
    simp
  have d := test_divergence (g := fun _ => 0) hJ c cp div
  simp only [e,neg_mul,integral_neg,Finset.sum_neg_distrib,neg_neg,mul_zero,integral_zero] at d
  simpa only [mul_comm] using d.symm

end Zitter.SelfField
