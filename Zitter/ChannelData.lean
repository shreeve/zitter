/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PolarChannel
import Zitter.AxialColumn

/-!
# The aligned channel is polarized and external

A translational symmetry of the scalar potential passes through
the wave operator to the source in Lorenz gauge. Here the
transverse Gaussian breaks that symmetry.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {b m k t : ℝ} {x : Spacetime} {y : Space}

theorem channel_polarized (m b k : ℝ) (x : Spacetime) :
    axialCurrent (channelWave m b k x) 3 = waveCurrent (channelWave m b k x) 0 := by
  have h (v : Col) (hu : v 1 = 0 ∧ v 3 = 0) : sigmaZ v = v := by
    funext i
    fin_cases i <;> simp [sigmaZ, hu.1, hu.2]
  rw [axial_z, spinProjection, h _ (channel_aligned _ _ _ _), ← columnPair_self, columnPair]
  ring

theorem channel_pseudoscalar (m : ℝ) (hb : 0 < b) (k : ℝ) (x : Spacetime) :
    pseudoDensity (channelWave m b k x) =
      -x 3 / √(b^2 + x 3^2) * waveCurrent (channelWave m b k x) 0 :=
  channel_overlap m hb k x

/-- The scalar component of any Lorenz-gauge sourced potential
preserves its exact translations in the number-density source. -/
theorem translated_scalar_source {q : ℝ} {a : Pot} {ψ : Spinor}
    (src : MaxwellSource q a ψ) (hq : q ≠ 0) {v : Spacetime}
    (h : ∀ z, a (z + v) 0 = a z 0) (x : Spacetime) :
    waveCurrent (ψ (x + v)) 0 = waveCurrent (ψ x) 0 := by
  obtain ⟨D, all⟩ := src
  have d (i) (y) : D i (y + v) 0 = D i y 0 := by
    obtain ⟨_,p,_,_⟩ := all (y + v)
    obtain ⟨_,r,_,_⟩ := all y
    have u := hasDerivAt_pi.mp (p i).1 0
    simp only [add_right_comm y v, h] at u
    exact u.unique (hasDerivAt_pi.mp (r i).1 0)
  obtain ⟨E,p,_,w⟩ := all (x + v)
  obtain ⟨F,r,_,z⟩ := all x
  have dd (i) : E i 0 = F i 0 := by
    have u := hasDerivAt_pi.mp (p i).2 0
    simp only [add_right_comm x v, d] at u
    exact u.unique (hasDerivAt_pi.mp (r i).2 0)
  have u := congrFun w 0
  have f := congrFun z 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dd] at u f
  exact mul_left_cancel₀ hq (u.symm.trans f)

/-- The density changes under a transverse translation even though
the scalar potential stays fixed. No nonzero amplitude is a source. -/
theorem channel_external (m b : ℝ) (hk : k ≠ 0) :
    ¬ MaxwellSource 1 (channelPotential m b) (channelWave m b k) := by
  intro src
  have p := translated_scalar_source src one_ne_zero (v := basis 1)
    (fun z => by simp [channelPotential, basis]) 0
  have z : 0 < k^2 * exp (-2*m * √(b^2)) := mul_pos (sq_pos_of_ne_zero hk) (exp_pos _)
  have e : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  simp only [zero_add, channel_density] at p
  have g : k^2 * (exp (-1) * exp (-2*m * √(b^2))) = k^2 * exp (-2*m * √(b^2)) := by
    simpa [basis] using p
  rw [mul_left_comm] at g
  exact (mul_lt_of_lt_one_left z e).ne g

end Zitter.SelfField
