/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ReviewFromGap
import Zitter.ScreenScaling

/-!
# Bare coupling in the convention of Roberts and Williams

For Nf = 1 and μ = B(0), α in Eq. (4.14) is 3π/(s-T). Its
difference from the limiting value is proportional at leading order
to exp(-T) T^(11/2). No limiting identification with a pole mass
is used.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real MeasureTheory
open scoped Interval

/-- The excess of the input appearing in (4.14) over its limiting
value at inverse coupling d. -/
def rwExcess (s T d : ℝ) := 3 * π / (s - T) - 3 * π / d

/-- Leading coefficient for the bare coupling difference itself. -/
def rwAmplitude (d : ℝ) := 3 * π * criticalNorm ^ 2 / (10 * criticalMass d ^ 2 * d ^ 2)

theorem rw_amplitude_pos {d : ℝ} (hd : 4.5 ≤ d) : 0 < rwAmplitude d := by
  have hm := critical_mass_pos hd
  have hc := critical_norm_pos
  have hp : 0 < d := by linarith
  unfold rwAmplitude
  positivity

/-- Match the polarization and nonlinear weight in energy units B(0) = 1.
The derivatives of W are with respect to log x. -/
theorem rw_polarization {s T x : ℝ} (ha : 2 ≤ s - T) (hx : 0 ≤ x) :
    let α := 3 * π / (s - T)
    let ω := 1 + α / (3 * π) * log (exp T / (1 + x))
    let v := -α / (3 * π) * logSlope x
    logScreen s x = (s - T) * ω ∧
    rwWeight s x = 3 * α / (4 * π) * (ω + v) / ω ^ 2 := by
  intro α ω v
  have hp : 0 < s - T := by linarith
  have hu : logScreen s x = (s - T) * ω := by
    unfold logScreen ω α
    rw [log_div (exp_pos _).ne' (by positivity), log_exp]
    field_simp
    ring
  have hv : -logSlope x = (s - T) * v := by
    unfold v α
    field_simp
  refine ⟨hu, ?_⟩
  unfold rwWeight screenWeight
  rw [hu, sub_eq_add_neg, hv, ← mul_add, mul_pow]
  unfold α
  field_simp
  ring

variable {S T : ℕ → ℝ} {B P : ℕ → ℝ → ℝ} {d : ℝ}

/-- Any family of differential solutions at increasing log hierarchies
has the stated leading difference in the coupling of (4.14). -/
theorem rw_scaled (h : ∀ i, RWGap (S i) (T i) (B i) (P i))
    (ht : Tendsto T atTop atTop) (hd : 4.5 ≤ d) (he : screenB d = 0) :
    Tendsto (fun i => exp (T i) * rwExcess (S i) (T i) d / T i ^ (5.5 : ℝ))
      atTop (𝓝 (rwAmplitude d)) := by
  let G (i) : ScreenBranch := ⟨T i, _, _, _, _, (h i).toRunning,
    (screen_long (h i).weak (h i).toRunning (Or.inl rfl)).le⟩
  have hs : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun i => by linarith [(h i).band]) ht
  have hu : ∀ᶠ i in atTop, (G i).AtOffset (S i) 0 :=
    Eventually.of_forall fun _ => ScreenBranch.atOffset_log rfl
  have ho := ScreenBranch.offset_leading hs hu hd he
  have hv := ScreenBranch.input_limit hs hu hd he
  rw [sub_zero] at hv
  have hp : 0 < d := by linarith
  have hm := critical_mass_pos hd
  have ha := (ho.const_mul (3 * π)).div (hv.mul_const d) (by positivity)
  rw [show 3 * π * (criticalNorm ^ 2 / (10 * criticalMass d ^ 2)) / (d * d) =
    rwAmplitude d by unfold rwAmplitude; ring] at ha
  refine ha.congr' (Eventually.of_forall fun i => ?_)
  have hh : 0 < S i - T i := by linarith [(h i).band]
  have hz : 0 < T i := (G i).positive
  simp only [G, Pi.div_apply, rwExcess, add_zero]
  field_simp

/-- There are solutions in the regulated class beyond any prescribed T.
The window for the bare inverse coupling follows from the equation. -/
theorem rw_unbounded (L : ℝ) :
    ∃ s T B P, RWGap s T B P ∧ L ≤ T := by
  let s := max L 0 + 110
  have hs : 107 ≤ s := by unfold s; linarith [le_max_right L (0 : ℝ)]
  obtain ⟨t, b, p, r⟩ := rw_exists hs
  refine ⟨s, t, b, p, r, ?_⟩
  have hv := r.window.2
  unfold s at hv
  linarith [le_max_left L (0 : ℝ)]

/-- In the setting of Eq. (4.18) restricted to one active species,
μ = B(0) and the positive regulated branches of RWGap, the log-log
exponent is one half. A nonzero constant prefactor requires the
extra logarithmic power. Here exp(-T) = B(0)² / Λ² in physical units. -/
theorem rw_mass_law (h : ∀ i, RWGap (S i) (T i) (B i) (P i))
    (ht : Tendsto T atTop atTop) (hd : 4.5 ≤ d) (he : screenB d = 0) :
    let Δ := fun i => rwExcess (S i) (T i) d
    (∀ᶠ i in atTop, 0 < Δ i) ∧
    Tendsto Δ atTop (𝓝 0) ∧
    Tendsto (fun i => log (exp (-T i / 2)) / log (Δ i)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun i => exp (-T i) / Δ i) atTop (𝓝 0) ∧
    Tendsto (fun i => exp (-T i) * (-log (Δ i)) ^ (5.5 : ℝ) / Δ i)
      atTop (𝓝 (rwAmplitude d)⁻¹) := by
  intro Δ
  have hs := rw_scaled h ht hd he
  have ha := rw_amplitude_pos hd
  refine ⟨?_, ?_, (screen_ratio_limits ht ha hs).2⟩
  · filter_upwards [ht.eventually_gt_atTop 0, hs.eventually (lt_mem_nhds ha)] with i hi hv
    rw [lt_div_iff₀ (by positivity), zero_mul] at hv
    exact pos_of_mul_pos_right hv (exp_pos _).le
  · refine (hs.div_atTop ((tendsto_exp_div_rpow_atTop 5.5).comp ht)).congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with i hi
    simp only [Function.comp_apply, Δ]
    field_simp

end Zitter.MassScale
