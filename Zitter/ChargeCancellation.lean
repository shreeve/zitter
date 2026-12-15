/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PairedActions

/-!
# A local free spatial Dirac equation

If two waves are related by a square factor f², a weighted
combination of the opposite-charge operators reduces to 2f times
the free operator on the intermediate wave fψ. The factor need
only exist on the patch in question.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}
private abbrev plus := CorrelationCircle.P
private abbrev minus : M := 1 - CorrelationCircle.P
variable {φ : Spinor} {f : Spacetime → ℂ}

private theorem firstD_scale (hf : ContDiff ℝ 2 f) (hψ : ContDiff ℝ 2 ψ)
    (i : Fin 4) (x : Spacetime) :
    firstD (fun z => f z • ψ z) i x =
      f x • firstD ψ i x + firstD f i x • ψ x := by
  have d := (hf.differentiable (by decide) x).hasFDerivAt.smul
    (hψ.differentiable (by decide) x).hasFDerivAt
  unfold firstD
  erw [d.fderiv]
  rfl

private theorem cancel_kinetic (hψ : ContDiff ℝ 2 ψ) (hf : ContDiff ℝ 2 f)
    (link : φ =ᶠ[𝓝 x] fun z => f z ^ 2 • ψ z) (q : ℝ) (a : Pot) (i : Fin 4) :
    f x ^ 2 • kineticColumn q a ψ i x + kineticColumn (-q) a φ i x =
      (2*f x) • kineticColumn 0 0 (fun z => f z • ψ z) i x := by
  have e : firstD φ i x = firstD (fun z => f z • f z • ψ z) i x := by
    rw [firstD, link.fderiv_eq]
    simp only [firstD, smul_smul, sq]
  rw [kineticColumn, kineticColumn, kineticColumn, e, link.eq_of_nhds,
    firstD_scale hf (ψ := fun z => f z • ψ z) (hf.smul hψ), firstD_scale hf hψ]
  module

/-- Cancel opposite connections on a patch where the ratio admits
a smooth nonzero square root. Neither Maxwell nor Dirac is assumed. -/
theorem free_intermediate (hψ : ContDiff ℝ 2 ψ) (hf : ContDiff ℝ 2 f)
    (link : φ =ᶠ[𝓝 x] fun z => f z ^ 2 • ψ z) (nz : f x ≠ 0)
    (balance : f x ^ 2 • spatialAction q a ψ x + spatialAction (-q) a φ x = 0) :
    spatialAction 0 0 (fun z => f z • ψ z) x = 0 := by
  suffices h : (2 * f x) • spatialAction 0 0 (fun z => f z • ψ z) x = 0 from
    (smul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero nz)
  unfold spatialAction at balance ⊢
  rw [smul_neg, Finset.smul_sum] at balance ⊢
  simp_rw [← Matrix.mulVec_smul, ← cancel_kinetic hψ hf link q a, Matrix.mulVec_add,
    Finset.sum_add_distrib, neg_add]
  simpa only [← Matrix.mulVec_smul] using balance

/-- Orthogonality suffices for the local reduction in any prescribed
potential. No Maxwell equation is needed in this step. -/
theorem orthogonal_free_patch (eq : DiracMatrixA m 1 q a ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (hd : d ≠ 0)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (orth : ∀ z : Spacetime, z 0 ∈ Ioo 0 P → sectorOverlap (ψ z) = 0)
    (hx : x 0 ∈ Ioo 0 P)
    (hp : upperWeight (ψ x) ≠ 0) (hn : lowerWeight (ψ x) ≠ 0) :
    ∃ χ : Spinor, ContDiff ℝ 2 χ ∧ ∀ᶠ z in 𝓝 x,
      spatialAction 0 0 χ z = 0 ∧
        waveCurrent (χ z) 0 ^ 2 = upperWeight (ψ z) * lowerWeight (ψ z) := by
  have t : ∀ᶠ z in 𝓝 x, z 0 ∈ Ioo 0 P :=
    (continuous_apply (A := fun _ : Fin 4 => ℝ) 0).continuousAt (isOpen_Ioo.mem_nhds hx)
  have h : ∀ᶠ z in 𝓝 x, sectorOverlap (ψ z) = 0 := t.mono fun z hz => orth z hz
  obtain ⟨f,hf,he⟩ := local_sector_root hψ hp hn h
  have diff := mulVec_smooth plus hψ
  refine ⟨fun z => f z • plus.mulVec (ψ z), hf.smul diff, ?_⟩
  filter_upwards [he.eventually_nhds, t] with z ez hz
  obtain ⟨nz, nu, r, ep⟩ := ez.self_of_nhds
  obtain ⟨k,p⟩ := rate z hz
  have bal := relative_rate_scalar eq hψ hd (clock_local rate hz) p
  have w := paired_actions eq hψ p bal nu r
  refine ⟨free_intermediate diff hf ?_ nz w, ep⟩
  filter_upwards [ez] with y hy
  exact hy.2.2.1

/-- At every event where both sectors are present, a rigid relative
rate forces the product of the two weights to be the squared density
of a local solution to the free spatial equation. -/
theorem clock_free_patch (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hd : d ≠ 0)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (hx : x 0 ∈ Ioo 0 P)
    (hp : upperWeight (ψ x) ≠ 0) (hn : lowerWeight (ψ x) ≠ 0) :
    ∃ χ : Spinor, ContDiff ℝ 2 χ ∧ ∀ᶠ z in 𝓝 x,
      spatialAction 0 0 χ z = 0 ∧
        waveCurrent (χ z) 0 ^ 2 = upperWeight (ψ z) * lowerWeight (ψ z) := by
  refine orthogonal_free_patch eq hψ hd rate ?_ hx hp hn
  intro z hz
  have b := relative_clock_orthogonal eq src ha hψ hq hd rate hz (fun i => z i.succ)
  rwa [slice_space] at b

end Zitter.SelfField
