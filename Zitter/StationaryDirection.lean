/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StaticMaxwell
import Zitter.MeanFlux
import Zitter.NoRelativeClock

/-!
# Orienting the normalized current on a stationary wave

If the local first-order mass test is silent throughout a
nowhere-zero wave, j/σ has invariant square one. Choose its
future orientation once on spacetime. The direction can be
stationary even when the wave itself depends on time.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}

theorem continuous_fixed_sign {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {F : X → ℝ} (hF : Continuous F) (nz : ∀ x, F x ≠ 0) :
    (∀ x, 0 < F x) ∨ (∀ x, F x < 0) := by
  by_cases h : ∀ x, 0 < F x
  · exact Or.inl h
  push Not at h
  obtain ⟨x,hx⟩ := h
  right
  intro y
  by_contra! hy
  obtain ⟨z,hz⟩ := intermediate_value_univ x y hF (show (0:ℝ) ∈ Icc (F x) (F y) from ⟨hx,hy⟩)
  exact nz z hz


/-- A single sign orients the direction, even if the spinor has
time-dependent phase and spin. On a stationary current the resulting
future unit vector has zero time derivative. -/
theorem stationary_direction (hψ : ContDiff ℝ 2 ψ)
    (static : ∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z))
    (hs : ∀ z, scalarDensity (ψ z) ≠ 0)
    (sq : ∀ z, Q (waveCurrent (ψ z)) = scalarDensity (ψ z) ^ 2) :
    ∃ u : Pot, ContDiff ℝ 2 u ∧ (∀ z, firstD u 0 z = 0) ∧ (∀ z, Q (u z) = 1) ∧
      (∀ z, waveCurrent (ψ z) = |scalarDensity (ψ z)| • u z) ∧
      ∃ b : ℝ, b ^ 2 = 1 ∧ u = b • (massDirection ∘ densityMatrix ∘ ψ) := by
  let σ := fun z => scalarDensity (ψ z)
  have cs : Continuous σ := (smooth_scalar_order 2).continuous.comp hψ.continuous
  obtain ⟨b,hb,h⟩ : ∃ b : ℝ, b ^ 2 = 1 ∧ ∀ y, |σ y| = b * σ y := by
    rcases continuous_fixed_sign cs hs with pos|neg
    · exact ⟨1,by norm_num,fun y => by rw [abs_of_pos (pos y),one_mul]⟩
    exact ⟨-1,by norm_num,fun y => by rw [abs_of_neg (neg y),neg_one_mul]⟩
  let u := b • (massDirection ∘ densityMatrix ∘ ψ)
  have hu : ContDiff ℝ 2 u := contDiff_const.smul
    (show ContDiff ℝ 2 (massDirection ∘ densityMatrix ∘ ψ) from
      contDiff_iff_contDiffAt.mpr fun y => massDirection_smooth hψ (hs y))
  have e (y) : waveCurrent (ψ y) = |σ y| • u y := by
    simp only [h,u,Pi.smul_apply,Function.comp_apply,density_direction,smul_smul]
    have g : b * σ y * (b * (scalarDensity (ψ y))⁻¹) = 1 := by
      change b * σ y * (b * (σ y)⁻¹) = 1
      rw [mul_mul_mul_comm,← pow_two,hb,one_mul,mul_inv_cancel₀ (hs y)]
    rw [g,one_smul]
  have s (y) : |σ y| ≠ 0 := abs_ne_zero.mpr (hs y)
  have v (y) : u y = |σ y|⁻¹ • waveCurrent (ψ y) := by
    rw [e y,inv_smul_smul₀ (s y)]
  refine ⟨u,hu,?_,?_,e,b,hb,rfl⟩
  · apply invariant_time_derivative (hu.differentiable (by decide))
    intro y r
    have a : |σ (y + r • basis 0)| = |σ y| := by
      apply sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mp
      simp only [sq_abs,σ,← sq,static]
    rw [v,v y,a,static]
  intro y
  have z := sq y
  rw [e y, QuadraticMap.map_smul,smul_eq_mul,← pow_two,sq_abs] at z
  exact mul_left_cancel₀ (pow_ne_zero 2 (hs y)) (z.trans (mul_one _).symm)

/-- The time derivative drops out of continuity for a stationary
four-current. -/
theorem stationary_solenoidal (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (static : ∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z))
    (t : ℝ) (y : Space) :
    ∑ i : Fin 3, pd (fun w => waveCurrent (ψ (slice t w)) i.succ) i y = 0 := by
  have d (i) := ((smooth_current_order 2 i).comp hψ).differentiable (by decide)
  have e := current_divergence eq (hψ.of_le (by decide)) (slice t y)
  have z := invariant_time_derivative (d 0) (fun u r => congrFun (static u r) 0)
  simp only [Function.comp_def] at z
  rw [Fin.sum_univ_succ,z,zero_add] at e
  exact (Finset.sum_congr rfl fun i _ => pd_slice (d i.succ) t y i).trans e

/-- A stationary, nowhere-zero, self-sourced wave cannot have a
purely temporal current everywhere when its pseudoscalar vanishes. -/
theorem stationary_must_flow (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (static : ∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z))
    (hs : ∀ z, scalarDensity (ψ z) ≠ 0)
    (sq : ∀ z, Q (waveCurrent (ψ z)) = scalarDensity (ψ z) ^ 2)
    (t : ℝ) : ∃ j : Fin 3, ∃ y, waveCurrent (ψ (slice t y)) j.succ ≠ 0 := by
  by_contra! h
  have stop (z : Spacetime) (j : Fin 3) : waveCurrent (ψ z) j.succ = 0 := by
    have e : z + (t - z 0) • basis 0 = slice t (fun i => z i.succ) := by
      ext i
      fin_cases i <;> simp [slice,basis]
    rw [← static z (t-z 0),e,h]
  have pure (z) : upperWeight (ψ z) * lowerWeight (ψ z) = 0 := by
    have e := sq z
    rw [Q_apply,show waveCurrent (ψ z) 1 = 0 from stop z 0,
      show waveCurrent (ψ z) 2 = 0 from stop z 1,
      show waveCurrent (ψ z) 3 = 0 from stop z 2,
      ← (sector_weights _).1,← (sector_weights _).2] at e
    nlinarith
  have u := pure_patch_zero eq src ha hψ hq (x := 0) (Eventually.of_forall pure)
  apply hs 0
  simp [u,scalarDensity]

end Zitter.SelfField
