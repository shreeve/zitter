/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BentIntegrals
import Zitter.BendTarget
import Zitter.SpinWidth

/-!
# The full open interval of polarizations is sharp

For each target 0 < s < 1 fix the mass, coupling and total number.
The spin fraction is exactly s at every step. Only the width is
approximated. The fields are prescribed and need not stay bounded
as the error decreases.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {e L z k t : ℝ} {x : Spacetime} {y : Space}
variable {s ε : ℝ}

private theorem normalize_bend (he : 0 < e) (hL : e ≤ L) :
    ∃ k : ℝ, 0 < k ∧ (k ^ 2 * π * 2) * (∫ z in Ioi 0, bendNumber e L z) = 1 := by
  let N := π * 2 * (∫ z in Ioi 0, bendNumber e L z)
  have p : 0 < ∫ z in Ioi 0, bendNumber e L z := by
    simpa using bendNumber_moment_pos he (he.le.trans hL) 0
  have h : 0 < N := mul_pos (mul_pos pi_pos two_pos) p
  refine ⟨(√N)⁻¹, by positivity, ?_⟩
  rw [inv_pow, sq_sqrt h.le]
  convert inv_mul_cancel₀ h.ne' using 1
  unfold N
  ring

/-- For strictly partial polarization we can even require positive
density everywhere and identically zero spatial number current. -/
theorem sharp_partial_width (hs : 0 < s) (hu : s < 1) (hε : 0 < ε) :
    ∃ (ψ : Spinor) (a : Pot), ContDiff ℝ 1 ψ ∧ Continuous a ∧
      DiracMatrixA (1 / 2) 1 1 a ψ ∧ ¬ MaxwellSource 1 a ψ ∧
      (∀ x (r : ℝ), ψ (x + r • basis 0) = ψ x) ∧ (∀ t, chargeAt ψ t = 1) ∧
      (∀ x, 0 < waveCurrent (ψ x) 0) ∧ (∀ x (i : Fin 3), waveCurrent (ψ x) i.succ = 0) ∧
      ∀ t, (∫ y, axialCurrent (ψ (slice t y)) 3) = s ∧
        Integrable (fun y => y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0) ∧
        2 * (s + (1 - s) * log (1 - s)) ≤ (∫ y, y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0) ∧
        (∫ y, y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0) <
          2 * (s + (1 - s) * log (1 - s)) + ε := by
  obtain ⟨e,L,he,hL,hs',hw⟩ := bend_target hs hu hε
  obtain ⟨k,hk,n⟩ := normalize_bend he hL
  let ψ := bentWave e L k
  have c := bentWave_smooth he L k
  have eq := bent_dirac he hL k
  have num (t) : chargeAt ψ t = 1 := (bent_charge e L k t).trans n
  have w : 0 < k ^ 2 * π * 2 := by positivity
  refine ⟨ψ, _, c, bentPotential_continuous he L, eq, bent_external e L hk.ne',
    bentWave_steady _ _ _, num, bent_nonzero e L hk.ne', bent_rest _ _ _, ?_⟩
  intro t
  have spin : (∫ y, axialCurrent (ψ (slice t y)) 3) = s := by
    unfold ψ
    rw [bent_spin, hs', mul_left_comm, n, mul_one]
  have p : 0 < ∫ y : Space, y 2 ^ 2 * waveCurrent (ψ (slice t y)) 0 := by
    unfold ψ
    rw [bent_width]
    exact mul_pos w (bendNumber_moment_pos he (he.le.trans hL) 2)
  have i := Integrable.of_integral_ne_zero p.ne'
  refine ⟨spin,i,?_,?_⟩
  · have u : (∫ y, waveCurrent (ψ (slice t y)) 0) = 1 := (profile_charge ψ t).trans (num t)
    have ht (y) := steady_axial_time c (fun x r => congrArg densityMatrix
      (bentWave_steady _ _ _ x r)) (slice t y)
    have pos : 0 < ∫ y, waveCurrent (ψ (slice t y)) 0 := by rw [u]; norm_num
    have g := snapshot_spin_width eq c (by norm_num) ht pos 2 0 (by simpa [ψ] using i)
    have d : (∫ y, waveCurrent (bentWave e L k (slice t y)) 0) = 1 := u
    have j : (∫ y, axialCurrent (bentWave e L k (slice t y)) 3) = s := spin
    simpa [ψ, d, j, show (2:Fin 3).succ = 3 from rfl, abs_of_pos hs] using g.2.1
  unfold ψ
  rw [bent_width]
  have q := mul_lt_mul_of_pos_left hw w
  rw [mul_left_comm (k ^ 2 * π * 2) (2 * _ + ε), n, mul_one] at q
  exact q

end Zitter.SelfField
