/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CoupledGain
import Zitter.StationaryReadout

/-!
# Which calibrations identify the mass?

An unknown common gain multiplying the full density matrices
can change the inferred charge magnitude, while changing the
coordinate scale changes the mass. With a nonzero scalar somewhere
these are the only changes of parameters compatible with the data.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}
variable {r g k : ℝ}

/-- The two neighborhoods can be chosen before any candidate,
gain, or change of units is specified. Each comparison takes place
in the coordinates of the original wave. -/
theorem stationary_gain_comparison
    (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (static : ∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z))
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (occ : ∀ z, waveCurrent (ψ z) 0 ≠ 0) :
    ∃ x z : Spacetime, ∀ (r g n p : ℝ) (b : Pot) (φ : Spinor), 0 < r → 0 < g →
      DiracMatrixA n 1 p b φ → MaxwellSource p b φ → ContDiff ℝ 2 b → ContDiff ℝ 2 φ →
      (∀ᶠ y in 𝓝 x, densityMatrix (φ (r⁻¹ • y)) = g • densityMatrix (ψ y)) →
      (∀ᶠ y in 𝓝 z, densityMatrix (φ (r⁻¹ • y)) = g • densityMatrix (ψ y)) →
      n = r * m ∧ ((∃ w, scalarDensity (ψ w) ≠ 0) → p ^ 2 * g = q ^ 2 * r ^ 3) := by
  obtain ⟨x,z,h⟩ := stationary_two_neighborhoods eq src ha hψ hq static hi occ
  refine ⟨x,z,?_⟩
  intro r g n p b φ hr hg eq' src' hb hφ ob₁ ob₂
  let k := √(r ^ 3 / g)
  have hk : k ≠ 0 := ne_of_gt (by unfold k; positivity)
  have sk : k ^ 2 = r ^ 3 / g := Real.sq_sqrt (by positivity)
  obtain ⟨e,s,d,w,a⟩ := coupled_zoom_gain eq' src' hb hφ (inv_pos.mpr hr) hk
  have u {x : Spacetime}
      (obs : ∀ᶠ y in 𝓝 x, densityMatrix (φ (r⁻¹ • y)) = g • densityMatrix (ψ y)) :
      densityMatrix ∘ ψ =ᶠ[𝓝 x] densityMatrix ∘ (k • dilateWave r⁻¹ φ) := by
    filter_upwards [obs] with y hy
    simp only [Function.comp_apply,a,hy,smul_smul,sk]
    rw [show r ^ 3 / g * (r⁻¹) ^ 3 * g = 1 by field_simp,one_smul]
  obtain ⟨mn,cp⟩ := h _ _ _ _ e s d w (u ob₁) (u ob₂)
  refine ⟨?_,fun hz => ?_⟩
  · rw [mn,mul_inv_cancel_left₀ hr.ne']
  have p₂ := cp hz
  rw [div_pow,sk] at p₂
  rw [p₂]
  field_simp

/-- Exact compatibility of masses and charges for a prescribed
rescaling D'(x) = g D(rx). The converse constructs a full solution,
including the potential and its Lorenz condition. -/
theorem stationary_calibration_iff
    (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (static : ∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z))
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (occ : ∀ z, waveCurrent (ψ z) 0 ≠ 0)
    (hs : ∃ w, scalarDensity (ψ w) ≠ 0) (hr : 0 < r) (hg : 0 < g) (n p : ℝ) :
    (∃ (b : Pot) (φ : Spinor), DiracMatrixA n 1 p b φ ∧ MaxwellSource p b φ ∧
      ContDiff ℝ 2 b ∧ ContDiff ℝ 2 φ ∧
      ∀ z, densityMatrix (φ z) = g • densityMatrix (ψ (r • z))) ↔
      n = r * m ∧ p ^ 2 * g = q ^ 2 * r ^ 3 := by
  constructor
  · rintro ⟨b,φ,e,s,d,w,h⟩
    obtain ⟨x,z,u⟩ := stationary_gain_comparison eq src ha hψ hq static hi occ
    have a (y) : densityMatrix (φ (r⁻¹ • y)) = g • densityMatrix (ψ y) := by
      rw [h,smul_inv_smul₀ hr.ne']
    obtain ⟨m₀,p₀⟩ := u r g n p b φ hr hg e s d w (Eventually.of_forall a)
      (Eventually.of_forall a)
    exact ⟨m₀,p₀ hs⟩
  rintro ⟨rfl,v⟩
  have hp : p ≠ 0 := by
    intro h
    have u : 0 < q ^ 2 * r ^ 3 := by positivity
    simp only [h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at v
    exact u.ne v
  have qk : q / (q/p) = p := by field_simp
  have sk : (q/p)^2 * r^3 = g := by
    rw [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ hp)]
    linarith
  obtain ⟨e,s,d,w,h⟩ := coupled_zoom_gain eq src ha hψ hr (div_ne_zero hq hp)
  rw [qk] at e s
  exact ⟨_,_,e,s,d,w,fun z => (h z).trans (by rw [sk])⟩

end Zitter.SelfField
