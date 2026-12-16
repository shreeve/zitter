/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialSheet
import Zitter.ChannelSharp
import Zitter.ChannelData

/-!
# Examples at the boundary of strict spin alignment

Keeping the Maxwell source gives fully polarized infinite sheets,
with the density slope reading in every massive case. Keeping
finite number instead gives normalized waves in prescribed fields.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev State := Fin 4 → ℝ
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {m q : ℝ} {z : State}

/-- For every positive mass, nonzero coupling and nonzero initial
amplitude pair there is a C², fully aligned Maxwell--Dirac sheet with
maximal absolute log-density slope 2m and infinite particle number. -/
theorem aligned_sheet_exists (hm : 0 < m) (hq : q ≠ 0) (h : 0 < z 0 ^ 2 + z 1 ^ 2) :
    ∃ u : ℝ → State, u 0 = z ∧ ContDiff ℝ 2 u ∧
      (∀ y, HasDerivAt u (axialSheetFlow m q (u y)) y) ∧
      let ψ := fun x : Spacetime => axialSheetColumn (u (x 3))
      let a := fun x : Spacetime => axialSheetPotential q (u (x 3))
      ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 a ∧ DiracMatrixA m 1 q a ψ ∧ MaxwellSource q a ψ ∧
      (∀ x, 0 < waveCurrent (ψ x) 0 ∧ axialCurrent (ψ x) 3 = waveCurrent (ψ x) 0) ∧
      (∀ t, ¬ Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) ∧
      IsGreatest (range fun s => |deriv
        (fun r : ℝ => log (waveCurrent (ψ (r • basis 3)) 0)) s|) (2 * m) := by
  obtain ⟨u, e, c, d⟩ := axial_sheet_global hm.le q z
  obtain ⟨hc, ha⟩ := axial_sheet_regular c q
  have eq := axial_sheet_dirac hq d
  have src := axial_sheet_maxwell hq d
  have h₀ : 0 < u 0 0 ^ 2 + u 0 1 ^ 2 := by rwa [e]
  have pos (r) : 0 < waveCurrent (axialSheetColumn (u r)) 0 := by
    rw [axial_sheet_current]
    exact axial_density_pos hm.le h₀ d r
  refine ⟨u, e, c, d, hc, ha, eq, src, fun x => ⟨pos _, axial_sheet_spin _⟩, ?_, ?_⟩
  · intro t hi
    have v (y : Space) : ∀ᶠ x in 𝓝 (slice t y),
        |axialCurrent (axialSheetColumn (u (x 3))) 3| =
          waveCurrent (axialSheetColumn (u (x 3))) 0 :=
      Eventually.of_forall fun _ => by rw [axial_sheet_spin, abs_of_pos (pos _)]
    have b := aligned_slice_zero eq src ha hc hm.ne' hq hi v 0
    have w := pos (slice t 0 3)
    rw [b] at w
    simp [waveCurrent] at w
  have a := axial_sheet_ruler hm.le hq h₀ d zero_lt_one zero_lt_one
  simpa [axial_sheet_current, basis] using! a

/-- With a prescribed field the absolute spin projection can equal
the full duration even at finite number. The example fails Maxwell. -/
theorem aligned_external_exists :
    ∃ (ψ : Spinor) (a : Pot), ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 a ∧
      DiracMatrixA (1 / 2) 1 1 a ψ ∧ ¬ MaxwellSource 1 a ψ ∧
      (∀ t, chargeAt ψ t = 1) ∧ (∀ x, axialCurrent (ψ x) 3 = waveCurrent (ψ x) 0) ∧
      ∀ P : ℝ, 0 < P → (∫ z, |axialCurrent (profile ψ z) 3| ∂slab P) = P := by
  obtain ⟨k, hk, n, _⟩ := channel_normalization zero_lt_one
  obtain ⟨c, h⟩ := channel_smooth (1 / 2) zero_lt_one k
  refine ⟨_, _, c, h, channel_dirac _ zero_lt_one _, channel_external _ _ hk.ne', n,
    channel_polarized _ _ _, ?_⟩
  intro P hp
  simpa only [profile, channel_polarized, abs_of_nonneg (density_nonneg _)] using!
    (slab_charge c.continuous n hp).2

end Zitter.SelfField
