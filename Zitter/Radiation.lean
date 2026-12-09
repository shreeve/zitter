/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Circulation

/-!
# A charge circulating at the speed of light radiates without bound

P1 puts a point charge on a circle of radius `ħ/2m`, moving at the speed of light. Classical
electrodynamics says an accelerated point charge radiates. This file asks how much.

**Input from classical electrodynamics.** Liénard's formula for the power radiated by a point
charge `e` with velocity `β` and acceleration `a` (Gaussian units, `c = 1`):
`P = (2/3) e² γ⁶ (a² − (β × a)²)`, `γ² = 1/(1 − β²)` (`lienard`). It follows from the retarded
(Liénard–Wiechert) fields; it is taken here as the definition of the radiated power, not derived.

**Circular motion** (`circle_lienard`). On the circle `r(cos ωt, sin ωt, 0)` the velocity and
acceleration are computed by differentiation, `β ⊥ a`, and the power is
`(2/3) e² v⁴ / (r² (1 − v²)²)` with `v = rω` (`circlePower`).

**Unbounded as `v → 1`** (`circlePower_tendsto`). For `e ≠ 0` the power tends to infinity as the
speed approaches the speed of light; at `v = 1` Liénard's `γ` is infinite and the formula has no
value.

**The zitter radius** (`zitter_energy_per_turn`). On P1's circle, `r = ħ/2m`, with `e² = αħ`,
the energy radiated in one turn is `(8π/3) α m v³ / (1 − v²)²`. It exceeds the rest energy `m`
already at `v = 9/10` for `α ≥ 1/138` (`zitter_radiates_rest_energy`), and grows without bound
as `v → 1`.

**What this says about P1.** A point charge circling at `c` cannot be a classical radiating
charge: P1 needs an explicit **no-radiation postulate**. Hestenes 2025 asserts stability through
the "zilch" field (§IX.B–C) and calls the electron a superconducting current loop (§VIII.A);
neither is derived. A steady, smooth ring current — like the Gordon magnetization current of a
stationary Dirac state — produces static fields and does not radiate; the radiation comes from
concentrating the charge at a point that goes round.
-/

noncomputable section

namespace Zitter

open Real Filter Topology Matrix

/-- **Liénard's formula** (classical electrodynamics, Gaussian units, `c = 1`): the power radiated
by a point charge `e` with velocity `β` and acceleration `a`,
`(2/3) e² (a² − (β × a)²) / (1 − β²)³`. An input, not derived here. -/
def lienard (e : ℝ) (β a : Space) : ℝ :=
  (2 / 3) * e ^ 2 * (a ⬝ᵥ a - (β ⨯₃ a) ⬝ᵥ (β ⨯₃ a)) / (1 - β ⬝ᵥ β) ^ 3

/-- Uniform circular motion of radius `r` and angular frequency `ω` in the `x¹x²` plane. -/
def circle (r ω t : ℝ) : Space := ![r * cos (ω * t), r * sin (ω * t), 0]

/-- Its velocity. -/
def circleVel (r ω t : ℝ) : Space := ![-(r * ω * sin (ω * t)), r * ω * cos (ω * t), 0]

/-- Its acceleration. -/
def circleAcc (r ω t : ℝ) : Space := ![-(r * ω ^ 2 * cos (ω * t)), -(r * ω ^ 2 * sin (ω * t)), 0]

theorem hasDerivAt_circle (r ω t : ℝ) : HasDerivAt (circle r ω) (circleVel r ω t) t := by
  rw [hasDerivAt_pi]
  intro i
  have hc := ((hasDerivAt_id t).const_mul ω).cos
  have hs := ((hasDerivAt_id t).const_mul ω).sin
  fin_cases i
  · simpa [circle, circleVel, mul_comm, mul_left_comm, mul_assoc] using hc.const_mul r
  · simpa [circle, circleVel, mul_comm, mul_left_comm, mul_assoc] using hs.const_mul r
  · simpa [circle, circleVel] using hasDerivAt_const t (0 : ℝ)

theorem hasDerivAt_circleVel (r ω t : ℝ) : HasDerivAt (circleVel r ω) (circleAcc r ω t) t := by
  rw [hasDerivAt_pi]
  intro i
  have hc := ((hasDerivAt_id t).const_mul ω).cos
  have hs := ((hasDerivAt_id t).const_mul ω).sin
  fin_cases i
  · convert (hs.const_mul (r * ω)).neg using 1
    · funext s; simp [circleVel]
    · simp [circleAcc]; ring
  · convert hc.const_mul (r * ω) using 1
    · funext s; simp [circleVel]
    · simp [circleAcc]; ring
  · simpa [circleVel, circleAcc] using hasDerivAt_const t (0 : ℝ)

/-- The power radiated in circular motion at speed `v`, radius `r`. -/
def circlePower (e r v : ℝ) : ℝ := (2 / 3) * e ^ 2 * v ^ 4 / (r ^ 2 * (1 - v ^ 2) ^ 2)

/-- **Liénard's power on a circle.** With speed `v = rω`, `β ⊥ a`, `|a| = v²/r`, and the power is
`(2/3) e² v⁴ / (r² (1 − v²)²)`. -/
theorem circle_lienard (e r ω t : ℝ) (hr : r ≠ 0) (hv : (r * ω) ^ 2 ≠ 1) :
    lienard e (circleVel r ω t) (circleAcc r ω t) = circlePower e r (r * ω) := by
  have h1 := sin_sq_add_cos_sq (ω * t)
  have hvv : circleVel r ω t ⬝ᵥ circleVel r ω t = (r * ω) ^ 2 := by
    simp [circleVel, dotProduct, Fin.sum_univ_three]; linear_combination (r * ω) ^ 2 * h1
  have haa : circleAcc r ω t ⬝ᵥ circleAcc r ω t = (r * ω ^ 2) ^ 2 := by
    simp [circleAcc, dotProduct, Fin.sum_univ_three]; linear_combination (r * ω ^ 2) ^ 2 * h1
  have hx : (circleVel r ω t ⨯₃ circleAcc r ω t) ⬝ᵥ (circleVel r ω t ⨯₃ circleAcc r ω t) =
      (r * ω) ^ 2 * (r * ω ^ 2) ^ 2 := by
    simp [circleVel, circleAcc, cross_apply, dotProduct, Fin.sum_univ_three]
    linear_combination (r ^ 4 * ω ^ 6 * (sin (ω * t) ^ 2 + cos (ω * t) ^ 2 + 1)) * h1
  rw [lienard, hvv, haa, hx, circlePower]
  have h2 : (1 : ℝ) - (r * ω) ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  field_simp

/-- **The power is unbounded as the speed approaches `c`.** -/
theorem circlePower_tendsto {e r : ℝ} (he : e ≠ 0) (hr : r ≠ 0) :
    Tendsto (circlePower e r) (𝓝[<] 1) atTop := by
  have hc : 0 < (2 / 3) * e ^ 2 / r ^ 2 := by positivity
  have hnum : Tendsto (fun v : ℝ => (2 / 3) * e ^ 2 / r ^ 2 * v ^ 4) (𝓝[<] 1)
      (𝓝 ((2 / 3) * e ^ 2 / r ^ 2 * 1 ^ 4)) :=
    ((continuous_const.mul (continuous_pow 4)).tendsto 1).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun v : ℝ => (1 - v ^ 2) ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun v : ℝ => (1 - v ^ 2) ^ 2) (𝓝 1) (𝓝 ((1 - 1 ^ 2) ^ 2)) :=
        ((continuous_const.sub (continuous_pow 2)).pow 2).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with v hv
      have : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      exact pow_pos this 2
  have h := (tendsto_inv_nhdsGT_zero.comp hden)
  have := Tendsto.pos_mul_atTop (by simpa using hc) hnum h
  refine this.congr' ?_
  filter_upwards with v
  simp only [Function.comp, circlePower]
  field_simp

/-! ## On P1's circle -/

/-- The energy radiated in one turn at speed `v` on the zitter circle `r = ħ/2m`, with
`e² = αħ`: power times the period `2πr/v`. -/
def zitterTurnEnergy (α m v : ℝ) : ℝ := (8 * π / 3) * α * m * v ^ 3 / (1 - v ^ 2) ^ 2

/-- **Energy per turn on the zitter circle.** -/
theorem zitter_energy_per_turn {e α ħ m v : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (hv : v ≠ 0)
    (he : e ^ 2 = α * ħ) :
    circlePower e (ħ / (2 * m)) v * (2 * π * (ħ / (2 * m)) / v) = zitterTurnEnergy α m v := by
  simp only [circlePower, zitterTurnEnergy, he]
  by_cases h1 : (1 : ℝ) - v ^ 2 = 0
  · simp [h1]
  field_simp
  ring

/-- **More than the rest energy in one turn.** At `v = 9/10`, with `α ≥ 1/138` (the measured
`α ≈ 1/137.036`), the charge radiates more than `m c²` in every turn of the zitter circle. -/
theorem zitter_radiates_rest_energy {α m : ℝ} (hα : 1 / 138 ≤ α) (hm : 0 < m) :
    m < zitterTurnEnergy α m (9 / 10) := by
  have hπ := pi_gt_three
  simp only [zitterTurnEnergy]
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith [mul_pos hm (by linarith : (0 : ℝ) < α), mul_le_mul_of_nonneg_left hα hm.le,
    mul_pos hm (by linarith : (0 : ℝ) < π - 3)]

/-- And it grows without bound as `v → 1`. -/
theorem zitterTurnEnergy_tendsto {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    Tendsto (zitterTurnEnergy α m) (𝓝[<] 1) atTop := by
  have hc : 0 < (8 * π / 3) * α * m := by positivity
  have hnum : Tendsto (fun v : ℝ => (8 * π / 3) * α * m * v ^ 3) (𝓝[<] 1)
      (𝓝 ((8 * π / 3) * α * m * 1 ^ 3)) :=
    ((continuous_const.mul (continuous_pow 3)).tendsto 1).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun v : ℝ => (1 - v ^ 2) ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun v : ℝ => (1 - v ^ 2) ^ 2) (𝓝 1) (𝓝 ((1 - 1 ^ 2) ^ 2)) :=
        ((continuous_const.sub (continuous_pow 2)).pow 2).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with v hv
      have : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      exact pow_pos this 2
  have := Tendsto.pos_mul_atTop (by simpa using hc) hnum (tendsto_inv_nhdsGT_zero.comp hden)
  refine this.congr' ?_
  filter_upwards with v
  simp only [Function.comp, zitterTurnEnergy, div_eq_mul_inv]

/-- Non-vacuity of `lienard`: a charge at rest with no acceleration does not radiate, an
accelerated one does. -/
theorem lienard_rest (e : ℝ) : lienard e 0 0 = 0 := by simp [lienard]

theorem lienard_accel {e : ℝ} (he : e ≠ 0) : 0 < lienard e 0 (Pi.single 0 1) := by
  simp only [lienard, dotProduct, Fin.isValue, Fin.sum_univ_three, Pi.single_eq_same, mul_one,
      ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, Fin.reduceEq,
      map_zero, LinearMap.zero_apply, Pi.zero_apply, Finset.sum_const_zero, sub_zero, one_pow,
      div_one, Nat.ofNat_pos, div_pos_iff_of_pos_left, mul_pos_iff_of_pos_left]
  positivity

end Zitter
