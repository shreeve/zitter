/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DiracContinuity
import Zitter.NoFixedRates

/-!
# A relative rate determines the current acceleration

The kinetic rates of the two β sectors may share an arbitrary
real shift, with no regularity required of that shift. It drops
out of the derivatives of observable currents. The continuity
equation then places a pointwise restriction on the shift.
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
variable {c d : ℝ}
variable {x : Spacetime}

theorem rate_density (hψ : ContDiff ℝ 1 ψ)
    (p : kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x)) :
    firstD (fun y => waveCurrent (ψ y) 0) 0 x = 0 := by
  rw [current_derivative hψ x 0 0, ← current_pair 0 _ _ (q * η 0 * a x 0)]
  change 2 * (star (ψ x) ⬝ᵥ (currentMatrix 0).mulVec (kineticColumn q a ψ 0 x)).im = 0
  have e : currentMatrix 0 = 1 := by rw [current_entries]; rfl
  have w := real_quadratic _ _ (alpha_adjoint 0 (ψ x) (ψ x))
  rw [e, Matrix.one_mulVec] at w
  rw [p, e, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    Complex.add_im, Complex.smul_im, Complex.smul_im,
    real_quadratic _ _ (beta_adjoint (ψ x) (ψ x)), w, smul_zero, smul_zero, add_zero, mul_zero]

theorem rate_current (hψ : ContDiff ℝ 1 ψ)
    (p : kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x)) (i : Fin 3) :
    firstD (fun y => waveCurrent (ψ y) i.succ) 0 x =
      -(4*d) * displacementFlux i (ψ x) := by
  rw [current_derivative hψ x i.succ 0, ← current_pair i.succ _ _ (q * η 0 * a x 0)]
  change 2 * (star (ψ x) ⬝ᵥ (currentMatrix i.succ).mulVec (kineticColumn q a ψ 0 x)).im = _
  have e : currentMatrix i.succ = A i := by rw [current_entries]; fin_cases i <;> rfl
  have swap : A i * β₀ = -(β₀ * A i) := standard_relations.anti _ _ (Fin.succ_ne_zero i)
  rw [p, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, Complex.add_im, Complex.smul_im, Complex.smul_im,
    real_quadratic _ _ (alpha_adjoint _ _ _), smul_zero, zero_add, smul_eq_mul, e,
    Matrix.mulVec_mulVec, swap, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_im,
    displacementFlux, columnPair, K, Matrix.smul_mulVec, dotProduct_smul]
  simp only [smul_eq_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, β₀]
  ring

private theorem flux_derivative (hψ : ContDiff ℝ 1 ψ)
    (rate : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (i : Fin 3) :
    firstD (firstD (fun y => waveCurrent (ψ y) i.succ) 0) i.succ x =
      -(4*d) * firstD (fun y => displacementFlux i (ψ y)) i.succ x := by
  have h : firstD (fun y => waveCurrent (ψ y) i.succ) 0 =ᶠ[𝓝 x]
      fun y => -(4*d) * displacementFlux i (ψ y) := by
    filter_upwards [rate] with y hy
    obtain ⟨b, hb⟩ := hy
    exact rate_current hψ hb i
  have hc := ((displacementFlux_smooth i).comp hψ).differentiable one_ne_zero x
  rw [firstD, h.fderiv_eq, firstD]
  erw [(hc.hasFDerivAt.const_smul (-(4*d))).fderiv]
  rfl

/-- Even on a small open patch, a nonzero fixed relative rate
forces the displacement divergence to vanish. -/
theorem rate_divergence (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (hd : d ≠ 0)
    (rate : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y)) :
    columnPair (β₀.mulVec (ψ x)) (spatialAction q a ψ x) = 0 := by
  have hw : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  have hz : firstD (fun y => waveCurrent (ψ y) 0) 0 =ᶠ[𝓝 x] 0 := by
    filter_upwards [rate] with y hy
    obtain ⟨b, hb⟩ := hy
    exact rate_density hw hb
  have z : firstD (firstD (fun y => waveCurrent (ψ y) 0) 0) 0 x = 0 := by
    rw [firstD, hz.fderiv_eq]
    simp
  have a₁ := current_acceleration eq hψ x
  rw [Fin.sum_univ_succ, z, zero_add] at a₁
  simp_rw [flux_derivative hw rate, ← Finset.mul_sum] at a₁
  have a₂ := (mul_eq_zero.mp a₁).resolve_left (by simpa using hd)
  let y (i : Fin 3) := x i.succ
  have e : slice (x 0) y = x := by funext i; fin_cases i <;> rfl
  have h := displacement_divergence hw q a (x 0) y
  have deriv (i : Fin 3) : pd (fun z => displacementFlux i (ψ (slice (x 0) z))) i y =
      firstD (fun z => displacementFlux i (ψ z)) i.succ (slice (x 0) y) := by
    exact pd_slice (χ := fun z => displacementFlux i (ψ z))
      (((displacementFlux_smooth i).comp hw).differentiable one_ne_zero) (x 0) y i
  simp_rw [deriv, e] at h
  exact h.symm.trans a₂

/-- A local condition for a rigid relative kinetic rate 2d.
Both signs of d are covered. The common rate c can vary freely. -/
theorem relative_rate_scalar (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (hd : d ≠ 0)
    (rate : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (p : kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x)) :
    c * scalarDensity (ψ x) = (m - d) * waveCurrent (ψ x) 0 := by
  have z := rate_divergence eq hψ hd rate
  rw [spatialAction_time eq (hψ.differentiable (by decide)) x, p,
    show c • ψ x + d • β₀.mulVec (ψ x) - m • β₀.mulVec (ψ x) =
      c • ψ x + (d-m) • β₀.mulVec (ψ x) by module,
    columnPair_swap, columnPair_add, columnPair_smul, columnPair_smul,
    columnPair_self, beta_density] at z
  change c * columnPair (ψ x) (β₀.mulVec (ψ x)) = _
  linarith only [z]

end Zitter.SelfField
