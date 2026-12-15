/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ReturnCircle

/-!
# Matching the measured current velocity on a common path

For a fixed sign of the field parameter, every permitted
winding can be realized with the same current divided by
the density on the prescribed circle. The total charge is
normalized separately for each solution.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {r m V ω T ρ s q g : ℝ} {k n : ℕ} {γ : ℝ → Spacetime}
variable {z : ℂ}
variable {ψ : Spinor} {t : ℝ}

private theorem signed_ring_rate (hq : q ≠ 0) (hg : |g| = 3 + 2 * k)
    (hω : 0 < ω) (hne : z ≠ 0)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (nk : n ≤ k) (e : 2 * m = n * ω) :
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧ (∀ t, chargeAt ψ t = 1) ∧
      ∀ t, NullAt ψ (γ t) ∧ currentRate (ψ (γ t)) =
        basis 0 + (if 0 ≤ g then (-1 : ℝ) else 1) • hopfUnit (γ t) := by
  by_cases a : 0 ≤ g
  · rw [ite_eq_left a]
    rw [abs_of_nonneg a] at hg
    rw [hg]
    exact positive_ring_rate hq hω hne path nk e
  rw [ite_eq_right a]
  rw [abs_of_neg (not_le.mp a)] at hg
  obtain ⟨φ,w,d,l,c,y⟩ := positive_ring_rate (neg_ne_zero.mpr hq) hω hne path nk e
  rw [← hg] at d l
  obtain ⟨f,b⟩ := hopf_flip_full d w l
  rw [neg_neg,neg_neg] at f b
  refine ⟨_,flip_smooth w,f,b,fun t => (flip_charge φ t).trans (c t),fun t =>
    ⟨NullAt_flip.mpr (y t).1,?_⟩⟩
  have h := (y t).1.1.ne'
  apply currentRate_eq ((flip_density _).trans_ne h)
  intro i
  rw [flip_flow,flip_density,hopf_rate_components h (y t).2 i]
  ring

theorem currentRate_dilate (hr : 0 < r) (ψ : Spinor) (x : Spacetime) :
    currentRate (dilateWave r ψ x) = currentRate (ψ (r • x)) := by
  rw [currentRate,dilate_current hr,Pi.smul_apply,smul_eq_mul,mul_inv_rev,
    mul_smul,inv_smul_smul₀ (pow_ne_zero 3 hr.ne')]
  rfl

theorem scaled_circle_wave (hr : 0 < r) (hρ : 0 < ρ)
    (hω : 0 < ω) (hq : q ≠ 0) (hg : |g| = 3 + 2 * k)
    (nk : n ≤ k) (e : 2 * m = n * ω) :
    let γ := fun t => r⁻¹ • levelRing ρ 1 (ω / r) 0 (r * t)
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
      DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ ∧
      (∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1) ∧ NullTrack ψ γ ∧
      ∀ t, currentRate (ψ (γ t)) =
        basis 0 + (if 0 ≤ g then (-1 : ℝ) else 1) • hopfUnit (r • γ t) := by
  intro γ
  have p := div_pos hω hr
  have z : levelRatio ρ 1 0 ≠ 0 := by simp [levelRatio_zero hρ]
  have f : 2 * (m / r) = n * (ω / r) := by rw [← mul_div_assoc,e,mul_div_assoc]
  obtain ⟨ψ,h,d,k,c,y⟩ := signed_ring_rate hq hg p z
    (levelRing_projection hρ 1 (ω/r) 0) nk f
  have w : NullTrack ψ (levelRing ρ 1 (ω/r) 0) :=
    ⟨(levelRing_speed hρ 1 0 p).1,fun t => ⟨rfl,(y t).1⟩⟩
  have v := dilate_dirac d r
  rw [mul_div_cancel₀ _ hr.ne'] at v
  refine ⟨dilateWave r ψ,dilate_smooth h _ _,v,fun x => ?_,
    fun t => (dilate_charge hr ψ t).trans (c _),
    (dilate_null_track hr w).1,fun t => ?_⟩
  · rw [dilate_spatialAction (h.differentiable (by decide)),k,smul_zero]
  rw [currentRate_dilate hr]
  unfold γ
  rw [smul_inv_smul₀ hr.ne']
  exact (y _).2

end Zitter.SelfField
