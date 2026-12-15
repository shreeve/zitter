/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StressEscape
import Zitter.FieldMoment

/-!
# Can a fast flow persist when the entire rest energy equals the bare mass?

The answer for a confined, normalized classical Maxwell–Dirac wave follows
from stress escape. Time-averaged squared speed and the time-averaged
charge fraction above any fixed positive speed must then tend to zero.
No exact return, angular projection or stationary state is assumed.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory Filter Topology Set Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {m q E B K ε P : ℝ}

/-- The speed ceiling holds up to arbitrarily small errors at all
sufficiently large times if the stress does not spread linearly. -/
theorem confined_speed (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hb : 0 < B) (hk : 0 < K)
    (change : ∀ P : ℝ, 0 < P → momentumChange (totalStress q a ψ) P ≤ B)
    (size : ∀ P : ℝ, 0 < P → diagonalSize (totalStress q a ψ) P ≤ K * P)
    (tail : ∀ c : ℝ, 0 < c → Tendsto
      (fun P => outerStress (totalStress q a ψ) P (c*P) / P) atTop (𝓝 0))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, |E| <
      |m| * √(1 - (∫ z, speedDensity (profile ψ z) ∂slab P) / P) + ε := by
  let c := √(ε/(2*K)) * (ε/(4*B))
  have h := (tail c (by unfold c; positivity)).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/4))
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with P ht hp
  by_contra! gap
  have w := coupled_escape eq src ha hψ charge hd hp hb hk hε
    (change P hp) (size P hp) energy rfl gap
  rw [show √(ε/(2*K)) * (ε*P/(4*B)) = c*P by unfold c; ring] at w
  linarith [(div_lt_iff₀ hp).mp ht]

/-- If the absolute energy is the full positive bare mass, persistent
motion is impossible in charge-weighted mean square under confinement. -/
theorem confined_rest (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hb : 0 < B) (hk : 0 < K)
    (change : ∀ P : ℝ, 0 < P → momentumChange (totalStress q a ψ) P ≤ B)
    (size : ∀ P : ℝ, 0 < P → diagonalSize (totalStress q a ψ) P ≤ K * P)
    (tail : ∀ c : ℝ, 0 < c → Tendsto
      (fun P => outerStress (totalStress q a ψ) P (c*P) / P) atTop (𝓝 0))
    (hm : 0 < m) (energy : |∫ x, totalStress q a ψ 0 0 0 x| = m) :
    Tendsto (fun P => (∫ z, speedDensity (profile ψ z) ∂slab P) / P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  have h := confined_speed eq src ha hψ charge hd hb hk change size tail rfl
    (by positivity : 0 < m*r/2)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with P ht hp
  let V := (∫ z, speedDensity (profile ψ z) ∂slab P) / P
  obtain ⟨v, v₁, _⟩ := slab_speed hψ.continuous charge hp (V := V) rfl
  have root : √(1 - V) ≤ 1 - V/2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg V]⟩
  rw [energy, abs_of_pos hm] at ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg v]
  apply (mul_lt_mul_iff_right₀ hm).mp
  change m < m * √(1-V) + m*r/2 at ht
  linarith [mul_le_mul_of_nonneg_left root hm.le]

/-- If the current speed is at least u on S, control the charge in S
by the integrated speed density. The set can move with the field. -/
theorem fast_portion (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (S : Set (ℝ × Space)) (hs : MeasurableSet S)
    {u : ℝ} (hu : 0 < u)
    (fast : ∀ z ∈ S, u * waveCurrent (profile ψ z) 0 ≤ ‖current3 (profile ψ z)‖) :
    (∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P ≤
      ((∫ z, speedDensity (profile ψ z) ∂slab P) / P) / u^2 := by
  have hi := (slab_charge hψ charge hp).1
  have h (z : ℝ × Space) :
      S.indicator (fun y => waveCurrent (profile ψ y) 0) z * u^2 ≤ speedDensity (profile ψ z) := by
    by_cases e : z ∈ S
    · rw [indicator_of_mem e]
      have hρ := density_nonneg (profile ψ z)
      have sq := pow_le_pow_left₀ (mul_nonneg hu.le hρ) (fast z e) 2
      rw [current3_sq] at sq
      rcases hρ.eq_or_lt with hz | hpos
      · rw [← hz, zero_mul]
        exact (speed_range _).1
      rw [speedDensity, le_div_iff₀ hpos]
      linarith
    · rw [indicator_of_notMem e, zero_mul]
      exact (speed_range _).1
  have b := integral_mono ((hi.indicator hs).mul_const (u^2))
    (speed_integrable hψ charge hp) h
  rw [integral_mul_const, integral_indicator hs] at b
  rw [le_div_iff₀ (by positivity : 0 < u^2), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right b hp.le

/-- Apply to the conclusion of confined_rest. Every measurable part
of the wave travelling at least at speed u > 0 has vanishing long-time
average charge, even if the region of interest moves. -/
theorem fast_charge_vanishes (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (rest : Tendsto (fun P => (∫ z, speedDensity (profile ψ z) ∂slab P) / P) atTop (𝓝 0))
    (S : Set (ℝ × Space)) (hs : MeasurableSet S) {u : ℝ} (hu : 0 < u)
    (fast : ∀ z ∈ S, u * waveCurrent (profile ψ z) 0 ≤ ‖current3 (profile ψ z)‖) :
    Tendsto (fun P => (∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P) / P) atTop (𝓝 0) := by
  have ht := rest.div_const (u^2)
  rw [zero_div] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℝ)] with P he hp
  have h : 0 ≤ ∫ z in S, waveCurrent (profile ψ z) 0 ∂slab P :=
    integral_nonneg fun z => density_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h hp.le)]
  exact (fast_portion hψ charge hp S hs hu fast).trans_lt he

end Zitter.SelfField
