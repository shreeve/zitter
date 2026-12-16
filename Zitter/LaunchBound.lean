/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FlashChoices
import Zitter.HopfLabel

/-!
# How long can a speed cap hold?

At one instant the optimal mass in units of the inverse
field length is twice the speed cap. Even intermittent
readings accumulating at a finite time cannot sustain that
endpoint. A strictly smaller mass admits a nonempty open
window. The all-time threshold was proved in TrackBound.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {s r : ℝ} {x : Spacetime}

theorem scaled_launch_bound (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    q ≠ 0 ∧ |g| = 5 ∧ m * lossDen (r • γ s) ≤ 2 * r * pathSpeed γ s := by
  obtain ⟨e,u,z,c,b⟩ := unscale_shell hr eq hψ zero charge shell
  obtain ⟨y,d,k⟩ := unscale_sampling hr h spots
  obtain ⟨hq,hg,_,p⟩ := round_spot_transverse (mul_pos (inv_pos.mpr hr) hm).ne'
    e u z c b d.differentiableAt k
  dsimp only at y
  have rate : 0 ≤ pathSpeed γ s := norm_nonneg _
  have pos := lossDen_pos (r • γ s)
  rw [y,pathSpeed,d.deriv] at p
  have a : (r⁻¹*m * lossDen (r • γ s) / 2) ^ 2 ≤ pathSpeed γ s ^ 2 :=
    by rw [← p]; exact sub_le_self _ (sq_nonneg _)
  have w := (sq_le_sq₀ (by positivity) rate).mp a
  refine ⟨hq,hg,?_⟩
  field_simp at w
  linarith

theorem lossDen_center (x : Spacetime) :
    1 ≤ lossDen x ∧ (lossDen x = 1 ↔ ∀ i : Fin 3, x i.succ = 0) := by
  unfold lossDen
  refine ⟨by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)],?_⟩
  constructor
  · intro h i
    have a : x 1 = 0 := by nlinarith [sq_nonneg (x 2),sq_nonneg (x 3)]
    have b : x 2 = 0 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 3)]
    have c : x 3 = 0 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
    fin_cases i
    · exact a
    · exact b
    exact c
  intro h
  have u : x 1 = 0 := h 0
  have v : x 2 = 0 := h 1
  have w : x 3 = 0 := h 2
  rw [u,v,w]
  norm_num

/-- The endpoint is isolated even if the speed cap need only
hold at a sequence of times. The track itself follows flashes
throughout and is differentiable, with no continuity of the
derivative assumed. -/
theorem scaled_window_bound (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ) (cap : ∃ᶠ w in 𝓝[≠] s, pathSpeed γ w ≤ V) :
    m < 2 * r * V := by
  have bound w := (scaled_launch_bound hr hm eq hψ zero charge shell
    (path.1 w) (Eventually.of_forall path.2).frequently).2.2
  by_contra! h
  have origin (w) (c : pathSpeed γ w ≤ V) (i : Fin 3) : γ w i.succ = 0 := by
    have e : lossDen (r • γ w) = 1 := by
      apply le_antisymm _ (lossDen_center _).1
      apply le_of_mul_le_mul_left _ hm
      rw [mul_one]
      exact (bound w).trans ((mul_le_mul_of_nonneg_left c (by positivity)).trans h)
    have a := (lossDen_center _).2.mp e i
    rw [Pi.smul_apply,smul_eq_mul] at a
    exact (mul_eq_zero.mp a).resolve_left hr.ne'
  have d : (fun i : Fin 3 => deriv γ s i.succ) = 0 := by
    funext i
    exact (frequent_constant_deriv (hasDerivAt_pi.mp (path.1 s).hasDerivAt i.succ)
      (cap.mono fun w c => origin w c i)).2
  have b := bound s
  rw [pathSpeed,d,(radius3_zero_iff 0).mpr rfl,mul_zero] at b
  exact (mul_pos hm (lossDen_pos _)).not_ge b

theorem launch_energy_speed (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) (u : ℝ) :
    let E := ∫ y, radiationStress (dilatePotential r (hopfPotential q g)) 0 0 (slice u y)
    25 * π ^ 2 * m * lossDen (r • γ s) ≤ 2 * (q ^ 2 * E) * pathSpeed γ s := by
  intro E
  obtain ⟨hq,hg,b⟩ := scaled_launch_bound hr hm eq hψ zero charge shell h spots
  have e : q^2*E = _ := scaled_five_energy hq hg hr u
  rw [e]
  linear_combination 25*π^2*b

theorem launch_energy_cost (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r))
    (cap : pathSpeed γ s ≤ 1) (ha : q ^ 2 / (4 * π) ≤ 1 / 137) (u : ℝ) :
    let E := ∫ y, radiationStress (dilatePotential r (hopfPotential q g)) 0 0 (slice u y)
    1344.99 * m < E := by
  intro E
  obtain ⟨hq,hg,b⟩ := scaled_launch_bound hr hm eq hψ zero charge shell h spots
  have w := mul_le_mul_of_nonneg_left (lossDen_center (r • γ s)).1 hm.le
  have e : q^2*E = _ := scaled_five_energy hq hg hr u
  have p : m ≤ 2 * r := by nlinarith
  have a := (div_le_iff₀ (by positivity : 0 < 4*π)).mp ha
  have d : 2 * 1344.99 * q^2 < 25 * π^2 := by
    linarith only [a,mul_lt_mul_of_pos_right pi_gt_d6 pi_pos,pi_pos]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg q)
  linarith only [mul_lt_mul_of_pos_right d hm,mul_le_mul_of_nonneg_left p (sq_nonneg π),e]

end Zitter.SelfField
