/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ClockCommutator

/-!
# Electric field under two rates with arbitrary common shift

The weight s and the product g = cs are smooth. This suffices to
project the space-time commutator, even at the zeros of s. There is
no derivative of c anywhere in the result.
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

variable {s g : Spacetime → ℝ}

private theorem weighted_derivative (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (hs : ContDiff ℝ 1 s) (hg : ContDiff ℝ 1 g)
    (rate : ∀ᶠ z in 𝓝 x, ∃ k : ℝ, kineticColumn q a ψ 0 z =
      k • ψ z + d • β₀.mulVec (ψ z) ∧ g z = k * s z)
    (p : kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x)) (gs : g x = c * s x) (i : Fin 4) :
    s x • kineticColumn q a (kineticColumn q a ψ 0) i x =
      s x • (c • kineticColumn q a ψ i x + d • β₀.mulVec (kineticColumn q a ψ i x)) +
        (firstD g i x - c * firstD s i x) • (Complex.I • ψ x) := by
  let φ := kineticColumn q a ψ 0
  have l : Tendsto (fun r : ℝ => x + r • basis i) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun r : ℝ => x + r • basis i) by fun_prop).tendsto 0
  have e : (fun z => s z • (φ z - d • β₀.mulVec (ψ z))) =ᶠ[𝓝 x]
      fun z => g z • ψ z := by
    filter_upwards [rate] with z hz
    obtain ⟨k, pk, gk⟩ := hz
    unfold φ
    rw [pk, add_sub_cancel_right, gk, smul_smul, mul_comm]
  have f := first_line (hψ.differentiable (by decide)) x i
  have h := first_line ((smooth_kineticColumn ha hψ q 0).differentiable one_ne_zero) x i
  have w := ((first_line (hs.differentiable one_ne_zero) x i).smul
    (h.sub ((mulVec_line β₀ f).const_smul d))).unique
    (((first_line (hg.differentiable one_ne_zero) x i).smul f).congr_of_eventuallyEq
      (e.comp_tendsto l))
  simp only [Pi.sub_apply, Pi.smul_apply, zero_smul, add_zero, p, gs, add_sub_cancel_right] at w
  have id := congrArg (fun u : Col => Complex.I • u) w
  rw [kineticColumn, p, kineticColumn, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
  linear_combination (norm := module) id

private theorem time_pair (i : Fin 3) (u : Col) :
    columnPair (Complex.I • β₀.mulVec u) ((K i).mulVec u) = -waveCurrent u i.succ := by
  have h : currentMatrix i.succ = A i := by rw [current_entries]; fin_cases i <;> rfl
  rw [← current_entry, h, columnPair, K, Matrix.smul_mulVec, StarModule.star_smul,
    smul_dotProduct, dotProduct_smul, beta_adjoint, Matrix.mulVec_mulVec,
    ← mul_assoc, show β₀ * β₀ = 1 from standard_relations.square 0, one_mul]
  simp [← mul_assoc]

private theorem orthogonal_sum (u : Col) (f : Fin 3 → ℝ) (i : Fin 3) :
    columnPair (∑ j, f j • (K j).mulVec u) ((K i).mulVec u) = f i * waveCurrent u 0 := by
  have e : columnPair (∑ j, f j • (K j).mulVec u) ((K i).mulVec u) =
      ∑ j, f j * columnPair ((K j).mulVec u) ((K i).mulVec u) := by
    simp only [Fin.sum_univ_three, columnPair_add, columnPair_smul]
  rw [e]
  simp [displacement_pair]

theorem weighted_projection (eq : DiracMatrixA m 1 q a ψ)
    (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (hs : ContDiff ℝ 1 s) (hg : ContDiff ℝ 1 g)
    (rate : ∀ᶠ z in 𝓝 x, ∃ k : ℝ, kineticColumn q a ψ 0 z =
      k • ψ z + d • β₀.mulVec (ψ z) ∧ g z = k * s z)
    (p : kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x)) (gs : g x = c * s x)
    (i : Fin 3) :
    s x * (q * strength a i.succ 0 x * waveCurrent (ψ x) 0) =
      s x * (4*d*c * displacementFlux i (ψ x)) -
        (firstD g 0 x - c * firstD s 0 x) * waveCurrent (ψ x) i.succ -
        (firstD g i.succ x - c * firstD s i.succ x) * waveCurrent (ψ x) 0 := by
  have k := weighted_commutator eq ha hψ p (w := fun j => firstD g j x - c * firstD s j x)
    (weighted_derivative ha hψ hs hg rate p gs)
  have h := congrArg (fun v => columnPair v ((K i).mulVec (ψ x))) k
  rw [columnPair_smul, orthogonal_sum, columnPair_add, columnPair_smul, columnPair_smul,
    sub_eq_add_neg, ← neg_one_smul ℝ, columnPair_add, columnPair_smul, columnPair_smul,
    orthogonal_sum, time_pair] at h
  have hw : spatialAction q a ψ x = c • ψ x + (d-m) • β₀.mulVec (ψ x) := by
    rw [spatialAction_time eq (hψ.differentiable (by decide)), p]
    module
  rw [hw, columnPair_add, columnPair_smul, columnPair_smul, columnPair_swap (β₀.mulVec _),
    displacement_orthogonal] at h
  unfold displacementFlux
  linarith only [h]

end Zitter.SelfField
