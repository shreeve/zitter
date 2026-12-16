/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SelfField

/-!
# Why a stationary Dirac equation implies the dilation identity

Dilate all arguments of a symmetric quadratic form. The derivative is twice
the derivative obtained by dilating one argument. For the Coulomb form the
factor is four. Testing the stationary equation with a dilated column then
determines the virial coefficient without assuming an energy minimum.
-/

noncomputable section
namespace Zitter.SelfField
open Filter
open scoped RealInnerProductSpace Topology

private theorem half_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × E → ℝ) (p : ℝ → E) {d : ℝ}
    (hp : DifferentiableAt ℝ p 1) (h : DifferentiableAt ℝ F (p 1, p 1))
    (symm : ∀ᶠ r in 𝓝 (1 : ℝ), F (p r, p 1) = F (p 1, p r))
    (diag : HasDerivAt (fun r => F (p r, p r)) d 1) :
    HasDerivAt (fun r => F (p r, p 1)) (d/2) 1 := by
  let L := fderiv ℝ F (p 1, p 1)
  let a := deriv p 1
  have hc := hasDerivAt_const (1 : ℝ) (p 1)
  have h₁ : HasDerivAt (fun r => F (p r, p 1)) (L (a, 0)) 1 :=
    h.hasFDerivAt.comp_hasDerivAt 1 (hp.hasDerivAt.prodMk hc)
  have h₂ : HasDerivAt (fun r => F (p 1, p r)) (L (0, a)) 1 :=
    h.hasFDerivAt.comp_hasDerivAt 1 (hc.prodMk hp.hasDerivAt)
  have h₃ : HasDerivAt (fun r => F (p r, p r)) (L (a, a)) 1 :=
    h.hasFDerivAt.comp_hasDerivAt 1 (hp.hasDerivAt.prodMk hp.hasDerivAt)
  have e := h₁.unique (h₂.congr_of_eventuallyEq symm)
  have b := h₃.unique diag
  rw [show (a, a) = (a, (0:E)) + (0, a) by simp, map_add] at b
  exact (show L (a, 0) = d/2 by linarith) ▸ h₁

/-- A weak stationary test on a family of profiles. K and U are the
diagonal derivatives of the quadratic and interaction forms. This also
applies to compression along just one coordinate. -/
theorem mixed_test {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ b t v : H} {m ω K U : ℝ} (eq : t + m • b + v = ω • ψ)
    (p : ℝ → H) (q : ℝ × ℝ → ℝ) (c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (hq : DifferentiableAt ℝ q (1, 1)) (hc : DifferentiableAt ℝ c ((1, 1), (1, 1)))
    (qSym : ∀ᶠ r in 𝓝 (1 : ℝ), q (r, 1) = q (1, r))
    (cSym : ∀ᶠ r in 𝓝 (1 : ℝ), c ((r, r), (1, 1)) = c ((1, 1), (r, r)))
    (cPair : ∀ᶠ r in 𝓝 (1 : ℝ), c ((r, 1), (1, 1)) = c ((1, r), (1, 1)))
    (qd : HasDerivAt (fun r => q (r, r)) K 1)
    (cd : HasDerivAt (fun r => c ((r, r), (r, r))) U 1)
    (qTest : ∀ᶠ r in 𝓝 (1 : ℝ), q (r, 1) = ⟪p r, t + m • b - ω • ψ⟫)
    (cTest : ∀ᶠ r in 𝓝 (1 : ℝ), c ((r, 1), (1, 1)) = ⟪p r, v⟫) :
    K = -U/2 := by
  have dq := half_diagonal q (fun r => r) (by fun_prop) hq qSym qd
  have dc := half_diagonal c (fun r => (r, r)) (by fun_prop) hc cSym cd
  have cp : DifferentiableAt ℝ (fun z => c (z, (1, 1))) (1, 1) :=
    hc.comp (1, 1) (f := fun z : ℝ × ℝ => (z, ((1, 1) : ℝ × ℝ))) (by fun_prop)
  have dv := half_diagonal (fun z => c (z, (1, 1))) (fun r => r) (by fun_prop) cp cPair dc
  have e : HasDerivAt (fun _ : ℝ => (0:ℝ)) (K/2 + U/2/2) 1 := by
    refine (dq.add dv).congr_of_eventuallyEq ?_
    filter_upwards [qTest, cTest] with r h₁ h₂
    change 0 = q (r,1) + c ((r,1), (1, 1))
    rw [h₁, h₂, ← inner_add_right, ← eq, sub_add_cancel_left, neg_add_cancel, inner_zero_right]
  linarith [e.unique (hasDerivAt_const _ _)]

/-- The mixed quadratic overlap q is that of T + mβ − ω and c is the
polarized Coulomb interaction. Their diagonal scaling, symmetry within
and between pairs and differentiability near unit dilation are inputs.
Only one column is varied when testing the equation. -/
theorem dilation_test {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ b t v : H} {m ω : ℝ} (eq : t + m • b + v = ω • ψ)
    (p : ℝ → H) (q : ℝ × ℝ → ℝ) (c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (hq : DifferentiableAt ℝ q (1, 1)) (hc : DifferentiableAt ℝ c ((1, 1), (1, 1)))
    (qSym : ∀ᶠ r in 𝓝 (1 : ℝ), q (r, 1) = q (1, r))
    (cSym : ∀ᶠ r in 𝓝 (1 : ℝ), c ((r, r), (1, 1)) = c ((1, 1), (r, r)))
    (cPair : ∀ᶠ r in 𝓝 (1 : ℝ), c ((r, 1), (1, 1)) = c ((1, r), (1, 1)))
    (qScale : ∀ᶠ r in 𝓝 (1 : ℝ), q (r, r) = r * ⟪ψ, t⟫ + (m * ⟪ψ, b⟫ - ω * ‖ψ‖ ^ 2))
    (cScale : ∀ᶠ r in 𝓝 (1 : ℝ), c ((r, r), (r, r)) = r * ⟪ψ, v⟫)
    (qTest : ∀ᶠ r in 𝓝 (1 : ℝ), q (r, 1) = ⟪p r, t + m • b - ω • ψ⟫)
    (cTest : ∀ᶠ r in 𝓝 (1 : ℝ), c ((r, 1), (1, 1)) = ⟪p r, v⟫) :
    HasDerivAt (compressedEnergy m ⟪ψ, b⟫ ⟪ψ, t⟫ ⟪ψ, v⟫) 0 1 := by
  have id' := hasDerivAt_id' (1 : ℝ)
  have qd : HasDerivAt (fun r => q (r, r)) ⟪ψ, t⟫ 1 := by
    have a := (id'.mul_const ⟪ψ, t⟫).add_const (m * ⟪ψ, b⟫ - ω * ‖ψ‖^2)
    rw [one_mul] at a
    exact a.congr_of_eventuallyEq qScale
  have cd : HasDerivAt (fun r => c ((r, r), (r, r))) ⟪ψ, v⟫ 1 := by
    have a := id'.mul_const ⟪ψ, v⟫
    rw [one_mul] at a
    exact a.congr_of_eventuallyEq cScale
  rw [compression_iff]
  exact mixed_test eq p q c hq hc qSym cSym cPair qd cd qTest cTest

end Zitter.SelfField
