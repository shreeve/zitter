/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundVirial

/-!
# Sharp weighted current bounds and their equality condition
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E a r : ℝ} {V P Q : ℝ → ℝ} {n : ℕ}

/-- The local slack in the current bound is an exact square, for every real
radial pair. This also tracks the equality case of the integrated bounds. -/
theorem current_square_defect (P Q : ℝ → ℝ) (r : ℝ) (ha : 0 < a) (hu : a < 1) :
    density P Q r - root a * balance P Q r - a * flow P Q r =
      (1 + root a) * (Q r - ratio a * P r) ^ 2 := by
  unfold density balance flow
  linear_combination -P r ^ 2 * ratio_balance ha hu + 2 * P r * Q r * ratio_right a

theorem angular_match (P Q : ℝ → ℝ) (r : ℝ) (ha : 0 < a) (hu : a < 1)
    (e : Q r = ratio a * P r) :
    balance P Q r = root a * density P Q r ∧ flow P Q r = a * density P Q r := by
  rw [balance, flow, density, e]
  constructor
  · linear_combination -P r ^ 2 * ratio_balance ha hu
  · linear_combination -P r ^ 2 * ratio_double ha hu

theorem Radial.moment_defect (h : Radial m E V P Q) (ha : 0 < a) (hu : a < 1)
    (i : IntegrableOn (fun r => invPower n r * density P Q r) (Ioi 0)) :
    let slack := invMoment n (density P Q) - root a * invMoment n (balance P Q) -
      a * invMoment n (flow P Q)
    0 ≤ slack ∧ (slack = 0 ↔ ∀ r, 0 < r → Q r = ratio a * P r) := by
  let g (s : ℝ) := invPower n s * density P Q s -
    root a * (invPower n s * balance P Q s) - a * (invPower n s * flow P Q s)
  have j := (h.inverse_balance i).integrable.const_mul (root a)
  have k := (h.inverse_flow i).integrable.const_mul a
  have ij : IntegrableOn (fun s => invPower n s * density P Q s -
      root a * (invPower n s * balance P Q s)) (Ioi 0) := i.integrable.sub j
  have ig : IntegrableOn g (Ioi 0) := ij.integrable.sub k
  have v : (∫ s in Ioi (0 : ℝ), g s) =
      invMoment n (density P Q) - root a * invMoment n (balance P Q) -
        a * invMoment n (flow P Q) := by
    unfold g invMoment
    rw [integral_sub ij k, integral_sub i j, integral_const_mul, integral_const_mul]
  have sq (s : ℝ) : g s = invPower n s * ((1 + root a) * (Q s - ratio a * P s) ^ 2) := by
    rw [← current_square_defect P Q s ha hu]
    unfold g
    ring
  have c (s : ℝ) (hs : 0 < s) : ContinuousAt g s := by
    rw [funext sq]
    exact ((continuousAt_id.pow n).inv₀ (pow_ne_zero _ hs.ne')).mul
      (continuousAt_const.mul (((h.lower s hs).continuousAt.sub
        (continuousAt_const.mul (h.upper s hs).continuousAt)).pow 2))
  have ga := root_pos ha hu
  have pos (s : ℝ) (hs : 0 < s) : 0 ≤ g s := by
    rw [sq]
    exact mul_nonneg (invPower_nonneg _ hs) (by positivity)
  dsimp only
  rw [← v]
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun s hs => pos s hs), ?_, ?_⟩
  · intro z s hs
    have e := zero_on_ray ig pos c z s hs
    by_contra hn
    rw [sq, invPower] at e
    exact (show 0 < (s ^ n)⁻¹ * ((1 + root a) * (Q s - ratio a * P s) ^ 2) from
      mul_pos (by positivity) (mul_pos (by positivity)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))).ne e.symm
  · intro eq
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    rw [sq, eq s hs, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]

theorem Radial.inverse_estimates (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (p : ∀ r, 0 < r → 0 < P r)
    (f : AntitoneOn (fraction P Q) (Ioi 0)) (ha : 0 < a) (hu : a < 1)
    (e : betaMean P Q = root a)
    (i : IntegrableOn (fun r => invPower n r * density P Q r) (Ioi 0)) :
    root a * invMoment n (density P Q) ≤ invMoment n (balance P Q) ∧
    invMoment n (flow P Q) ≤ a * invMoment n (density P Q) ∧
    (invMoment n (flow P Q) = a * invMoment n (density P Q) ↔
      ∀ r, 0 < r → Q r = ratio a * P r) := by
  have bt : root a * invMoment n (density P Q) ≤ invMoment n (balance P Q) := by
    rw [← e]
    exact h.weighted_balance d l p f (invPower_order n) i (h.inverse_balance i)
  have q := h.moment_defect ha hu i
  have s := mul_le_mul_of_nonneg_left bt (root_pos ha hu).le
  have u := congrArg (fun y => y * invMoment n (density P Q)) (root_sq ha hu)
  have b : invMoment n (flow P Q) ≤ a * invMoment n (density P Q) := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith [q.1]
  refine ⟨bt, b, fun eq => q.2.mp (le_antisymm ?_ q.1), fun w => ?_⟩
  · rw [eq]
    linarith
  · rw [invMoment, invMoment, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [(angular_match P Q r ha hu (w r hr)).2]
    ring

/-- Gauge freedom matters here. The constant component ratio identifies the electric
potential up to its additive constant. It is fixed once V tends to zero at infinity. -/
theorem Radial.ratio_gauge (h : Radial m E V P Q) (d : Regular P Q)
    (p : ∀ r, 0 < r → 0 < P r) (hm : 0 < m) (ha : 0 < a) (hu : a < 1) :
    (∀ r, 0 < r → Q r = ratio a * P r) ↔
      ∀ r, 0 < r → V r = point a r + (E - m * root a) := by
  constructor
  · intro e r hr
    have w := h.wronskian (ground_radial m ha hu) hr
    have z : (fun t => P t * small m a t - Q t * ground m a t) =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hr] with t ht
      rw [e t ht, small]
      ring
    have t := w.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq z)
    have l : 0 < P r * ground m a r + Q r * small m a r := by
      rw [e r hr, small]
      have := ratio_pos ha
      have := p r hr
      have := ground_pos m a hr
      positivity
    linarith [(mul_eq_zero.mp t).resolve_right l.ne']
  · intro e r hr
    have g : Radial m (m * root a) (point a) P Q := by
      constructor
      · intro s hs
        refine (h.upper s hs).congr_deriv ?_
        rw [e s hs]
        ring
      · intro s hs
        refine (h.lower s hs).congr_deriv ?_
        rw [e s hs]
        ring
    exact (g.ratio_at_iff d (source_point ha) p hm ha hu hr).mpr (fun _ _ => rfl)

end Zitter.BoundElectron
