/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChargeMatch

/-!
# Two different masses with identical current readings

The same coefficient normalizes two pairs precisely when their
charge costs agree. This is equality of all four current components
on a moving fibre and of density on an entire stationary torus.
The potential is prescribed and no Maxwell source equation is used.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}
variable {g M r : ℝ} {ψ φ : Spinor} {a b : ℕ}

/-- A C² solution in the prescribed potential at unit field length,
with zero spatial action and one unit of number charge at every time.
Positivity of mass, when needed, is a separate hypothesis. -/
structure UnitHopfMode (q g m : ℝ) (ψ : Spinor) : Prop where
  smooth : ContDiff ℝ 2 ψ
  dirac : DiracMatrixA m 1 q (hopfPotential q g) ψ
  zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0
  charge : ∀ t, chargeAt ψ t = 1

theorem unitHopfMode_iff (q g m : ℝ) :
    (∃ ψ, UnitHopfMode q g m ψ) ↔ q ≠ 0 ∧ ∃ k : ℕ, |g| = 3 + 2 * k := by
  rw [← hopf_spectrum q g m]
  constructor
  · rintro ⟨ψ,h⟩
    exact ⟨ψ,h.smooth,h.dirac,h.charge,h.zero⟩
  rintro ⟨ψ,h,d,c,b⟩
  exact ⟨ψ,h,d,b,c⟩

theorem unitHopfMode_examples (hq : q ≠ 0) (m : ℝ) :
    (∃ ψ, UnitHopfMode q 7 m ψ) ∧ ¬(∃ ψ, UnitHopfMode q 6 m ψ) ∧
      ¬(∃ ψ, UnitHopfMode 0 7 m ψ) := by
  simp only [unitHopfMode_iff,abs_of_pos (by norm_num : (0:ℝ) < 7),
    abs_of_pos (by norm_num : (0:ℝ) < 6)]
  refine ⟨⟨hq,2,by norm_num⟩,?_,fun h => h.1 rfl⟩
  rintro ⟨_,k,h⟩
  have e : (6:ℕ) = 3 + 2*k := by exact_mod_cast h
  omega

theorem UnitHopfMode.flip (h : UnitHopfMode q g m ψ) :
    UnitHopfMode (-q) (-g) m (fun x => sectorFlip (ψ x)) := by
  obtain ⟨e,b⟩ := hopf_flip_full h.dirac h.smooth h.zero
  exact ⟨flip_smooth h.smooth,e,b,fun t => (flip_charge ψ t).trans (h.charge t)⟩

theorem UnitHopfMode.dilate (h : UnitHopfMode q g m ψ) (hr : 0 < r) :
    let φ := dilateWave r ψ
    let A := dilatePotential r (hopfPotential q g)
    ContDiff ℝ 2 φ ∧ DiracMatrixA (r*m) 1 q A φ ∧
      (∀ x, spatialAction q A φ x = 0) ∧ (∀ t, chargeAt φ t = 1) := by
  refine ⟨dilate_smooth h.smooth _ _,dilate_dirac h.dirac r,fun x => ?_,
    fun t => (dilate_charge hr ψ t).trans (h.charge _)⟩
  rw [dilate_spatialAction (h.smooth.differentiable (by decide)),h.zero,smul_zero]

theorem ringPowerWave_unit (hi : i ≤ k) (hj : j ≤ k) (hq : q ≠ 0)
    (w : ‖c‖ ^ 2 * (ringWeight k i z + ringWeight k j z) = 1) (m : ℝ) :
    UnitHopfMode q (3 + 2*k) m (ringPowerWave k i j z c m) := by
  obtain ⟨h,e,d⟩ := ringPowerWave_equations hi hj hq z c m
  exact ⟨h,e,d,fun t => (ringPowerWave_charge hi hj _ _ _ t).trans w⟩

theorem matched_ring_modes (hi : i ≤ k) (hj : j ≤ k) (ha : a ≤ k) (hb : b ≤ k)
    (hq : q ≠ 0) (hz : z ≠ 0) (f : 2 * m + i * ω = j * ω)
    (f' : 2 * M + a * ω = b * ω)
    (w : ringWeight k i z + ringWeight k j z = ringWeight k a z + ringWeight k b z) :
    ∃ c : ℂ, c ≠ 0 ∧
      (let ψ := ringPowerWave k i j z c m
       let φ := ringPowerWave k a b z c M
       UnitHopfMode q (3 + 2*k) m ψ ∧ UnitHopfMode q (3 + 2*k) M φ ∧
       (∀ x, hopfU x ≠ 0 → ‖hopfRatio x‖ = ‖z‖ →
         waveCurrent (ψ x) 0 = waveCurrent (φ x) 0) ∧
       ∀ x, hopfU x ≠ 0 → hopfRatio x = ringPoint z ω (x 0) →
         NullAt ψ x ∧ NullAt φ x ∧ waveCurrent (ψ x) = waveCurrent (φ x)) := by
  let A := ringWeight k i z + ringWeight k j z
  have p : 0 < A := add_pos (ringWeight_pos hi hz) (ringWeight_pos hj hz)
  let c : ℂ := ↑((√A)⁻¹ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h : ‖c‖ ^ 2 * A = 1 := by
    rw [show c = ↑((√A)⁻¹ : ℝ) from rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      inv_pow,sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  refine ⟨c,hc,ringPowerWave_unit hi hj hq h m,ringPowerWave_unit ha hb hq (by rw [← w];exact h) M,
    fun x u e => ?_,fun x u e => ?_⟩
  · rw [ringPowerWave_density hi hj hz u e,ringPowerWave_density ha hb hz u e]
  exact ⟨ring_power_flash hi hj hz hc u e f,ring_power_flash ha hb hz hc u e f',
    (ring_power_current hi hj hz u e f c).trans (ring_power_current ha hb hz u e f' c).symm⟩

end Zitter.SelfField
