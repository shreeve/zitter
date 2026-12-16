/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpatialCorrelation
import Zitter.StaticExpansion

/-!
# Testing the static spatial Maxwell equation

Transfer both derivatives to a compact scalar test. The mixed
term cancels on pairing with an integrable divergence-free current.
The vector field need only be bounded, and no divergence gauge
is imposed on it.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

variable {f g h w : Space → ℝ} {a b s t C : ℝ} {x y : Space} {i j : Fin 3}
variable {V J : Fin 3 → Space → ℝ}
variable {c : ℝ}

private theorem mixed_pd_test (hf : ContDiff ℝ 2 f) (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) (i j : Fin 3) :
    (∫ y, w y * pd (pd f i) j y) = ∫ y, pd (pd w j) i y * f y := by
  have t {u v : Space → ℝ} (a : ContDiff ℝ 1 u) (b : ContDiff ℝ 1 v)
      (s : HasCompactSupport u) (k : Fin 3) :
      (∫ y, u y * pd v k y) = -(∫ y, pd u k y * v y) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := u) (g := v) (v := Pi.single k 1) (μ := volume)
      (((continuous_pd a k).mul b.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_pd s k).mul_right)
      ((a.continuous.mul (continuous_pd b k)).integrable_of_hasCompactSupport s.mul_right)
      ((a.continuous.mul b.continuous).integrable_of_hasCompactSupport s.mul_right)
      (fun y _ => a.differentiable one_ne_zero y)
      (fun y _ => b.differentiable one_ne_zero y)
  rw [t (hw.of_le (by decide)) (pd_smooth hf i) hc,
    t (pd_smooth hw j) (hf.of_le (by decide)) (hasCompactSupport_pd hc j), neg_neg]

private theorem ampere_compact_test (hV : ∀ j, ContDiff ℝ 2 (V j))
    (hJ : ∀ j, Continuous (J j))
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * J j y)
    (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) (j : Fin 3) :
    (∫ y, spatialLaplacian w y * V j y) =
      c * (∫ y, w y * J j y) + ∑ k, ∫ y, pd (pd w k) j y * V k y := by
  have e (y) : spatialLaplacian (V j) y =
      c * J j y + ∑ k, pd (pd (V k) j) k y := by
    have a := amp j y
    simp only [pd_subtract ((pd_smooth (hV _) _).differentiable one_ne_zero)
      ((pd_smooth (hV _) _).differentiable one_ne_zero),Finset.sum_sub_distrib] at a
    rw [← a,sub_add_cancel]
    rfl
  have int (k) : Integrable (fun y => w y * pd (pd (V k) j) k y) :=
    (hw.continuous.mul (continuous_pd (pd_smooth (hV k) j) k)).integrable_of_hasCompactSupport
      hc.mul_right
  have int₁ : Integrable (fun y => c * (w y * J j y)) :=
    ((hw.continuous.mul (hJ j)).integrable_of_hasCompactSupport hc.mul_right).const_mul _
  rw [← test_laplacian (hV j) hw hc]
  simp only [e, mul_add, mul_left_comm (w _) c,Finset.mul_sum]
  rw [integral_add int₁ (integrable_finsetSum _ fun k _ => int k),integral_const_mul,
    integral_finsetSum _ fun k _ => int k]
  simp only [mixed_pd_test (hV _) hw hc]

private theorem pd_shift (hw : ContDiff ℝ 1 w) (x : Space) (i : Fin 3) :
    pd (fun z => w (z-x)) i = fun y => pd w i (y-x) := by
  funext y
  simpa only [one_smul,one_mul] using scaled_pd hw 1 x y i

theorem translated_ampere_test (hV : ∀ j, ContDiff ℝ 2 (V j)) (hJ : ∀ j, Continuous (J j))
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * J j y)
    (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) (j : Fin 3) (x : Space) :
    (∫ y, spatialLaplacian w (y-x) * V j y) =
      c * (∫ y, w (y-x) * J j y) + ∑ k, ∫ y, pd (pd w k) j (y-x) * V k y := by
  have a : ContDiff ℝ 2 (fun z => w (z-x)) :=
    hw.comp (by fun_prop : ContDiff ℝ 2 (fun z : Space => z-x))
  have b : HasCompactSupport (fun z => w (z-x)) := hc.comp_homeomorph (Homeomorph.subRight x)
  have u := ampere_compact_test hV hJ amp a b j
  simpa only [spatialLaplacian,pd_shift (hw.of_le (by decide)),pd_shift (pd_smooth hw _)]
    using u


/-- A bounded kernel gives a genuine product integral even for
an L¹ input with no L² bound. -/
theorem spatial_kernel_pair (hi : Integrable f) (hw : Continuous w) (hb : ∀ x, ‖w x‖ ≤ C) :
    Integrable (fun x => f x * (∫ y, w (y-x) * f y)) ∧
    (∫ x, f x * (∫ y, w (y-x) * f y)) =
      ∫ p : Space × Space, (f p.1 * f p.2) * w (p.2-p.1) ∂volume.prod volume := by
  have t : Integrable (fun p : Space × Space => (f p.1 * f p.2) * w (p.2-p.1))
      (volume.prod volume) :=
    (hi.mul_prod hi).mul_bdd (hw.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun _ => hb _)
  have h (x) : f x * (∫ y, w (y-x) * f y) = ∫ y, (f x * f y) * w (y-x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
  simp only [h]
  exact ⟨t.integral_prod_left,integral_integral
    (f := fun x y => (f x * f y) * w (y-x)) t⟩

theorem second_test_integrable (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) (k j : Fin 3) :
    Integrable (pd (pd w k) j) :=
  (continuous_pd (pd_smooth hw k) j).integrable_of_hasCompactSupport
    (hasCompactSupport_pd (hasCompactSupport_pd hc k) j)

private theorem mixed_correlation_zero (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hi : ∀ i, Integrable (J i)) (div : ∀ y, ∑ i, pd (J i) i y = 0)
    (hg : Continuous g) (hb : ∀ z, ‖g z‖ ≤ C) (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) (k : Fin 3) :
    ∑ j, ∫ z, pd (pd w k) j z * spatialCorrelation (J j) g z = 0 := by
  have s (j) := spatialCorrelation_swap (hi j) (second_test_integrable hw hc k j) hg hb
  simp only [(s _).2]
  rw [← integral_finsetSum _ (fun j _ => (s j).1)]
  simp only [← Finset.sum_mul,translated_divergence hJ div (pd_smooth hw k)
    (hasCompactSupport_pd hc k),zero_mul,integral_zero]

private theorem correlation_component (hV : ∀ j, ContDiff ℝ 2 (V j))
    (hB : ∀ j z, ‖V j z‖ ≤ C) (hJ : ∀ j, ContDiff ℝ 1 (J j))
    (hi : ∀ i, Integrable (J i))
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * J j y)
    (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) (j : Fin 3) :
    (∫ z, spatialLaplacian w z * spatialCorrelation (J j) (V j) z) =
      c * (∫ x, J j x * (∫ y, w (y-x) * J j y)) +
        ∑ k, ∫ z, pd (pd w k) j z * spatialCorrelation (J j) (V k) z := by
  have t : Integrable (spatialLaplacian w) :=
    integrable_finsetSum _ fun k _ => second_test_integrable hw hc k k
  have u (k) := spatialCorrelation_test_integrable (hi j) (second_test_integrable hw hc k j)
    (hV k).continuous (hB k)
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuous hw.continuous
  have v := (spatial_kernel_pair (hi j) hw.continuous hb).1
  rw [spatialCorrelation_test (hi j) t (hV j).continuous (hB j)]
  simp only [translated_ampere_test hV (fun i => (hJ i).continuous) amp hw hc, mul_add,
    Finset.mul_sum, mul_left_comm (J j _) c]
  rw [integral_add (v.const_mul c) (integrable_finsetSum _ fun k _ => u k),integral_const_mul,
    integral_finsetSum _ fun k _ => u k]
  congr 1
  exact Finset.sum_congr rfl fun k _ =>
    (spatialCorrelation_test (hi j) (second_test_integrable hw hc k j)
      (hV k).continuous (hB k)).symm

/-- The Laplacian of the current-field correlation is the
autocorrelation of the current times the signed source coefficient,
as an identity on compact tests. -/
theorem ampere_correlation (hV : ∀ j, ContDiff ℝ 2 (V j))
    (hB : ∀ j z, ‖V j z‖ ≤ C) (hJ : ∀ j, ContDiff ℝ 1 (J j))
    (hi : ∀ i, Integrable (J i)) (div : ∀ y, ∑ i, pd (J i) i y = 0)
    (amp : ∀ j y, ∑ k, pd (fun z => pd (V j) k z - pd (V k) j z) k y = c * J j y)
    (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) :
    ∑ j, ∫ z, spatialLaplacian w z * spatialCorrelation (J j) (V j) z =
      c * ∑ j, ∫ x, J j x * (∫ y, w (y-x) * J j y) := by
  simp only [correlation_component hV hB hJ hi amp hw hc,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j k =>
    ∫ z, pd (pd w k) j z * spatialCorrelation (J j) (V k) z)]
  simp only [mixed_correlation_zero hJ hi div (hV _).continuous (hB _) hw hc,
    Finset.sum_const_zero,add_zero]

end Zitter.SelfField
