/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.STA

/-!
# The spacetime algebra is 16-dimensional, and a normed space

The 16 monomials `γ_{μ₁}⋯γ_{μₖ}` (`μ₁ < ⋯ < μₖ`) span the algebra. So it is finite-dimensional,
and it carries a norm (transported from coordinates in a basis; every norm on a
finite-dimensional space gives the same derivatives). With it, curves in the algebra have
ordinary derivatives, and multiplication satisfies the product rule (`HasDerivAt.sta_mul`).
-/

noncomputable section

namespace Zitter

open CliffordAlgebra

/-- The 16 basis monomials, in right-associated normal form. -/
def mono : Fin 16 → STA :=
  ![1, γ 0, γ 1, γ 2, γ 3, γ 0 * γ 1, γ 0 * γ 2, γ 0 * γ 3, γ 1 * γ 2, γ 1 * γ 3, γ 2 * γ 3,
    γ 0 * (γ 1 * γ 2), γ 0 * (γ 1 * γ 3), γ 0 * (γ 2 * γ 3), γ 1 * (γ 2 * γ 3),
    γ 0 * (γ 1 * (γ 2 * γ 3))]

/-- The span of the monomials. -/
abbrev V : Submodule ℝ STA := Submodule.span ℝ (Set.range mono)

/-- Close a goal `±m ∈ V` for a monomial `m`. -/
macro "mono_mem" : tactic =>
  `(tactic| ((try simp only [neg_mem_iff]); first
    | exact Submodule.subset_span ⟨0, rfl⟩ | exact Submodule.subset_span ⟨1, rfl⟩
    | exact Submodule.subset_span ⟨2, rfl⟩ | exact Submodule.subset_span ⟨3, rfl⟩
    | exact Submodule.subset_span ⟨4, rfl⟩ | exact Submodule.subset_span ⟨5, rfl⟩
    | exact Submodule.subset_span ⟨6, rfl⟩ | exact Submodule.subset_span ⟨7, rfl⟩
    | exact Submodule.subset_span ⟨8, rfl⟩ | exact Submodule.subset_span ⟨9, rfl⟩
    | exact Submodule.subset_span ⟨10, rfl⟩ | exact Submodule.subset_span ⟨11, rfl⟩
    | exact Submodule.subset_span ⟨12, rfl⟩ | exact Submodule.subset_span ⟨13, rfl⟩
    | exact Submodule.subset_span ⟨14, rfl⟩ | exact Submodule.subset_span ⟨15, rfl⟩))

theorem γ0_mul_mono (i : Fin 16) : γ 0 * mono i ∈ V := by
  fin_cases i <;> simp only [mono] <;> (simp only [Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, mul_one, Fin.mk_one, Matrix.cons_val_one, γ0_mul_γ0, Fin.reduceFinMk,
      Matrix.cons_val]) <;> (try sta_norm) <;> mono_mem

theorem γ1_mul_mono (i : Fin 16) : γ 1 * mono i ∈ V := by
  fin_cases i <;> simp only [mono] <;> (simp only [Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, mul_one, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val, γ1_mul_γ1, neg_mem_iff]) <;> (try sta_norm) <;> mono_mem

theorem γ2_mul_mono (i : Fin 16) : γ 2 * mono i ∈ V := by
  fin_cases i <;> simp only [mono] <;> (simp only [Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, mul_one, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val, γ2_mul_γ2, neg_mem_iff]) <;> (try sta_norm) <;> mono_mem

theorem γ3_mul_mono (i : Fin 16) : γ 3 * mono i ∈ V := by
  fin_cases i <;> simp only [mono] <;> (simp only [Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, mul_one, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val, γ3_mul_γ3, neg_mem_iff]) <;> (try sta_norm) <;> mono_mem

theorem γ_mul_mem (μ : Fin 4) {y : STA} (hy : y ∈ V) : γ μ * y ∈ V := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases μ
    exacts [γ0_mul_mono i, γ1_mul_mono i, γ2_mul_mono i, γ3_mul_mono i]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

/-- The monomials span the whole algebra. -/
theorem V_eq_top : V = ⊤ := by
  have key : ∀ x : STA, ∀ y ∈ V, x * y ∈ V := by
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      intro y hy; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hy
    | ι v =>
      intro y hy
      rw [show ι Q v = vec v from rfl, vec_eq]
      simp only [add_mul, smul_mul_assoc]
      exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (γ_mul_mem 0 hy))
        (Submodule.smul_mem _ _ (γ_mul_mem 1 hy))) (Submodule.smul_mem _ _ (γ_mul_mem 2 hy)))
        (Submodule.smul_mem _ _ (γ_mul_mem 3 hy))
    | mul a b ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)
    | add a b ha hb => intro y hy; rw [add_mul]; exact add_mem (ha y hy) (hb y hy)
  rw [eq_top_iff]
  intro x _
  simpa using key x 1 (Submodule.subset_span ⟨0, rfl⟩)

instance : Module.Finite ℝ STA :=
  ⟨V_eq_top ▸ Submodule.fg_span (Set.finite_range mono)⟩

/-! ## A norm -/

/-- Coordinates in a basis. -/
def coords : STA ≃ₗ[ℝ] (Fin (Module.finrank ℝ STA) → ℝ) := (Module.finBasis ℝ STA).equivFun

instance : NormedAddCommGroup STA :=
  NormedAddCommGroup.induced STA _ coords.toLinearMap coords.injective

instance : NormedSpace ℝ STA := NormedSpace.induced ℝ STA _ coords.toLinearMap

/-- Multiplication as a continuous bilinear map. -/
def mulCLM : STA →L[ℝ] STA →L[ℝ] STA :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (STA →ₗ[ℝ] STA) ≃ₗ[ℝ] (STA →L[ℝ] STA)).toLinearMap ∘ₗ
      LinearMap.mul ℝ STA)

@[simp] theorem mulCLM_apply (a b : STA) : mulCLM a b = a * b := rfl

/-- The product rule. -/
theorem HasDerivAt.sta_mul {f g : ℝ → STA} {f' g' : STA} {τ : ℝ} (hf : HasDerivAt f f' τ)
    (hg : HasDerivAt g g' τ) : HasDerivAt (fun t => f t * g t) (f τ * g' + f' * g τ) τ := by
  simpa using (mulCLM.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).hasDerivAt

theorem HasDerivAt.sta_reverse {f : ℝ → STA} {f' : STA} {τ : ℝ} (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun t => reverse (f t)) (reverse f') τ :=
  (LinearMap.toContinuousLinearMap (reverse (Q := Q))).hasFDerivAt.comp_hasDerivAt τ hf

theorem HasDerivAt.sta_vec {f : ℝ → Spacetime} {f' : Spacetime} {τ : ℝ} (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun t => vec (f t)) (vec f') τ :=
  (LinearMap.toContinuousLinearMap vec).hasFDerivAt.comp_hasDerivAt τ hf

/-- A linear left inverse of `vec`. -/
def projL : STA →ₗ[ℝ] Spacetime :=
  (LinearEquiv.ofInjective vec vec_injective).symm.toLinearMap ∘ₗ
    Submodule.projectionOnto _ _ (Submodule.exists_isCompl (LinearMap.range vec)).choose_spec

theorem projL_vec (x : Spacetime) : projL (vec x) = x := by
  simp only [projL, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [show vec x = ((⟨vec x, LinearMap.mem_range_self vec x⟩ : LinearMap.range vec) : STA)
    from rfl, Submodule.projectionOnto_apply_left]
  exact (LinearEquiv.ofInjective vec vec_injective).symm_apply_apply x

/-- The derivative of a vector-valued curve is a vector, and is the curve's own derivative. -/
theorem exists_hasDerivAt_of_vec {f : ℝ → Spacetime} {D : STA} {τ : ℝ}
    (hf : HasDerivAt (fun t => vec (f t)) D τ) : ∃ f', HasDerivAt f f' τ ∧ vec f' = D := by
  have h : HasDerivAt f (projL D) τ := by
    simpa [Function.comp_def, projL_vec] using
      (LinearMap.toContinuousLinearMap projL).hasFDerivAt.comp_hasDerivAt τ hf
  exact ⟨_, h, (HasDerivAt.sta_vec h).unique hf⟩

end Zitter
