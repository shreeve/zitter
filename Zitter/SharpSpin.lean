/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SharpPartial
import Zitter.SideWidth
import Zitter.ChannelSharp

/-!
# Optimal spin versus axial thickness for prescribed fields

Combine the cases of spin perpendicular to the axis, strictly
partial polarization, and full alignment. The mass, coupling,
normalization, center and coordinate stay fixed.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {b m k t : ℝ} {x : Spacetime} {y : Space}
variable {s ε : ℝ}

/-- Every point of the logarithmic lower envelope can be approached
at exactly the requested polarization, within the class of static
C¹ solutions in continuous real external potentials. The density
is strictly positive and the spatial current vanishes everywhere. -/
theorem sharp_spin_width (hs : 0 ≤ s) (hu : s ≤ 1) (hε : 0 < ε) :
    ∃ (ψ : Spinor) (a : Pot), ContDiff ℝ 1 ψ ∧ Continuous a ∧
      DiracMatrixA (1 / 2) 1 1 a ψ ∧ ¬ MaxwellSource 1 a ψ ∧
      (∀ x (r : ℝ), ψ (x + r • basis 0) = ψ x) ∧ (∀ t, chargeAt ψ t = 1) ∧
      (∀ x, 0 < waveCurrent (ψ x) 0) ∧ (∀ x (i : Fin 3), waveCurrent (ψ x) i.succ = 0) ∧
      ∀ t, (∫ y, axialCurrent (ψ (slice t y)) 3) = s ∧
        Integrable (fun y => y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0) ∧
        2 * (s + (1 - s) * log (1 - s)) ≤ (∫ y, y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0) ∧
        (∫ y, y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0) <
          2 * (s + (1 - s) * log (1 - s)) + ε := by
  rcases hs.eq_or_lt with z|hs
  · subst s
    let b := ε⁻¹
    have hb : 0 < b := inv_pos.mpr hε
    obtain ⟨k,hk,n,h⟩ := side_normalization hb
    obtain ⟨c,d⟩ := sideWave_smooth b k
    refine ⟨_, _, c, d, side_dirac b k, side_external hb hk.ne', sideWave_steady _ _,
      n, ?_, side_rest _ _, ?_⟩
    · intro x
      rw [side_density]
      positivity
    intro t
    refine ⟨by simp [side_spin],(h t).1,?_,?_⟩
    · rw [(h t).2]
      norm_num
      positivity
    rw [(h t).2, show 1 / (2 * b) = ε / 2 by unfold b; field_simp]
    norm_num
    exact hε
  rcases hu.eq_or_lt with z|hu
  · subst s
    let b := log (1 + ε / 4)
    have hb : 0 < b := log_pos (by linarith)
    have hε' : 2 * exp b < 2 + ε := by
      unfold b
      rw [exp_log (by positivity)]
      linarith
    obtain ⟨k,hk,n,h⟩ := channel_normalization hb
    let ψ := channelWave (1 / 2) b k
    have c := (channel_smooth (1 / 2) hb k).1.of_le (show 1 ≤ 2 by decide)
    have eq := channel_dirac (1 / 2) hb k
    refine ⟨_, _, c, (channel_smooth (1 / 2) hb k).2.continuous, eq,
      channel_external _ _ hk.ne', channel_steady _ _ _, n, ?_, channel_rest _ _ _, ?_⟩
    · intro x
      rw [channel_density]
      positivity
    intro t
    have d : (∫ y, waveCurrent (channelWave (1 / 2) b k (slice t y)) 0) = 1 :=
      (profile_charge ψ t).trans (n t)
    have ht (y) := steady_axial_time c (fun x r => congrArg densityMatrix
      (channel_steady _ _ _ x r)) (slice t y)
    have g := snapshot_spin_width eq c (by norm_num) ht (by rw [d]; norm_num) 2 0
      (by simpa using (h t).1)
    refine ⟨by simp_rw [channel_polarized]; exact d, (h t).1, ?_, ?_⟩
    · have v := g.2.1
      simp only [show (2:Fin 3).succ = 3 from rfl, channel_polarized, d] at v
      simpa using v
    simpa using (h t).2.trans_lt hε'
  exact sharp_partial_width hs hu hε

end Zitter.SelfField
