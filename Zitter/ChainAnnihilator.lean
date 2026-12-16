/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainTest

/-!
# Recover a kernel from finitely many moment constraints

An integrable function that annihilates every bounded measurable test
with n vanishing moments agrees almost everywhere with a sum of the
first n monomials. No regularity of the kernel is needed.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


private def tests : Submodule ℝ (ℝ → ℝ) where
  carrier := {h | Measurable h ∧ ∃ C : ℝ, ∀ v, ‖h v‖ ≤ C}
  zero_mem' := ⟨measurable_const,0,fun _ => le_of_eq (norm_zero : ‖(0 : ℝ)‖ = 0)⟩
  add_mem' := by
    rintro h g ⟨mh,B,b⟩ ⟨mg,C,c⟩
    exact ⟨mh.add mg,B+C,fun v => (norm_add_le _ _).trans (add_le_add (b v) (c v))⟩
  smul_mem' := by
    rintro a h ⟨mh,B,b⟩
    refine ⟨measurable_const.mul mh,‖a‖ * B,fun v => ?_⟩
    exact (norm_mul_le a _).trans (mul_le_mul_of_nonneg_left (b v) (norm_nonneg a))

variable {μ : Measure ℝ} {f : ℝ → ℝ} {n : ℕ}

private theorem test_int_mul (i : Integrable f μ) (h : tests) :
    Integrable (fun v => f v * h.val v) μ := by
  obtain ⟨m,B,b⟩ := h.property
  exact i.mul_bdd m.aestronglyMeasurable (Eventually.of_forall b)

private def form (i : Integrable f μ) : tests →ₗ[ℝ] ℝ where
  toFun h := ∫ v, f v * h.val v ∂μ
  map_add' h g := by
    simp only [Submodule.coe_add,Pi.add_apply,mul_add]
    exact integral_add (test_int_mul i h) (test_int_mul i g)
  map_smul' a h := by
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ a,integral_const_mul]

private theorem form_set (i : Integrable f μ) {s : Set ℝ} (hs : MeasurableSet s)
    (p : s.indicator (fun _ => (1 : ℝ)) ∈ tests) :
    form i ⟨_,p⟩ = ∫ v in s, f v ∂μ := by
  change (∫ v, f v * s.indicator (fun _ => (1 : ℝ)) v ∂μ) = _
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ s <;> simp [hv]

/-- The annihilator of the moment conditions. For n = 0 the conclusion
is equality to zero almost everywhere. -/
theorem annihilator [SigmaFinite μ] (i : Integrable f μ)
    (j : ∀ k < n, Integrable (fun v : ℝ => v^k) μ)
    (h : ∀ g : ℝ → ℝ, Measurable g → (∃ B : ℝ, ∀ v, ‖g v‖ ≤ B) →
      (∀ k < n, (∫ v, v^k * g v ∂μ) = 0) → (∫ v, f v * g v ∂μ) = 0) :
    ∃ c : Fin n → ℝ, ∀ᵐ v ∂μ, f v = ∑ k : Fin n, c k * v ^ k.val := by
  let L (k : Fin n) := form (j k.val k.isLt)
  have sp : form i ∈ Submodule.span ℝ (range L) := by
    apply mem_span_of_iInf_ker_le_ker
    intro g hg
    apply LinearMap.mem_ker.mpr
    exact h g.val g.property.1 g.property.2 fun k hk =>
      LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hg) ⟨k,hk⟩)
  obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp sp
  have ji (k : Fin n) := (j k.val k.isLt).const_mul (c k)
  have z : Integrable (fun v => ∑ k : Fin n, c k * v ^ k.val) μ :=
    integrable_finsetSum _ (fun k _ => ji k)
  refine ⟨c,ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => i.integrableOn) (fun _ _ _ => z.integrableOn) ?_⟩
  intro s hs _
  have p : s.indicator (fun _ => (1 : ℝ)) ∈ tests := by
    refine ⟨measurable_const.indicator hs,1,fun v => ?_⟩
    by_cases hv : v ∈ s <;> simp [hv]
  rw [← form_set i hs p, ← eq, LinearMap.sum_apply,
    integral_finsetSum _ (fun k _ => (ji k).integrableOn)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply,smul_eq_mul,integral_const_mul]
  exact congrArg (c k * ·) (form_set (j k.val k.isLt) hs p)

end Cut

end Zitter.BubbleChain
