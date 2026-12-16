/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.NullTrack

/-!
# A path sliding on the rotating fibre at constant speed

At low angular rate the speed V of the label can exceed
the speed of every horizontal rotation on the torus. A
change of angle along the moving fibre realizes the desired
constant speed for all time. No equation of charge transport
is being imposed on the label.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {m θ V : ℝ} {f : ℝ → ℝ}

/-- Positive root for the backward angular rate in units of the
chosen speed when the rotation contributes a fraction w in [0,1]. -/
def slideRate (w : ℝ) := (w + √(2-w^2))/2

theorem slideRate_examples : slideRate 1 = 1 ∧ slideRate 0 = √2/2 := by
  norm_num [slideRate]

theorem slideRate_outside : (slideRate 2)^2 + (2-slideRate 2)^2 ≠ 1 := by
  norm_num [slideRate,sqrt_eq_zero_of_nonpos]

theorem slideRate_data {w : ℝ} (a : 0 ≤ w) (b : w ≤ 1) :
    0 < slideRate w ∧ slideRate w ≤ 1 ∧ slideRate w ^ 2 + (w-slideRate w)^2 = 1 := by
  have p : 0 < 2-w^2 := by nlinarith
  have d : 0 < slideRate w := by unfold slideRate; positivity
  have e : slideRate w ^ 2 + (w-slideRate w)^2 = 1 := by
    unfold slideRate
    linear_combination sq_sqrt p.le / 2
  exact ⟨d,by nlinarith [sq_nonneg (w-slideRate w)],e⟩

theorem slideRate_curve (d : Continuous f) (h : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (V : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧
      ∀ t, HasDerivAt u (-V * slideRate (f (u t))) t := by
  have a (r) := slideRate_data (h r).1 (h r).2
  have c : Continuous (fun r => slideRate (f r)) := by unfold slideRate; fun_prop
  have k (r) : 1 ≤ (slideRate (f r))⁻¹ := by
    rw [← one_div,le_div_iff₀ (a r).1,one_mul]
    exact (a r).2.1
  obtain ⟨w,p,q⟩ := arclength_inverse (c.inv₀ (fun r => (a r).1.ne')) k
  refine ⟨fun r => w (-V*r),by simp [p],fun r => ?_⟩
  have z := (q (-V*r)).comp r ((hasDerivAt_id' r).const_mul (-V))
  simpa only [Function.comp_def,mul_one,Pi.inv_apply,inv_inv,mul_comm] using z

/-!
## Every constant label speed above the inner-circle speed

The unmixed normalized wave realizes the full range, without
changing its mass, potential or initial data. Intermediate
speeds come from horizontal circles. Faster labels combine
rotation with sliding along the moving tilted circle.
-/

theorem horizontal_nullTrack (hm : 0 < m) (lo : 2 * m * (√2 - 1) ≤ V)
    (hi : V ≤ 2 * m * (√2 + 1)) :
    ∃ γ : ℝ → Spacetime, NullTrack (rotatedPair m 0) γ ∧ ∀ s, pathSpeed γ s = V := by
  have p : 0 < 2*m := by positivity
  have a : √2 - 1 ≤ V/(2*m) := by rw [le_div_iff₀ p,mul_comm]; exact lo
  have b : V/(2*m) ≤ √2 + 1 := by rw [div_le_iff₀ p,mul_comm]; exact hi
  have e := cos_arccos (show -1 ≤ V/(2*m)-√2 by linarith)
    (show V/(2*m)-√2 ≤ 1 by linarith)
  obtain ⟨r,d⟩ := tilted_launch m (arccos (V/(2*m)-√2))
  refine ⟨_,r,fun s => ?_⟩
  rw [d,abs_of_pos p,e,
    show √2 + (V/(2*m)-√2) = V/(2*m) by ring,mul_div_cancel₀ _ p.ne']

private theorem speed_conversion {a b : ℝ} (hv : V ≠ 0) (e : b ^ 2 + (a / V - b) ^ 2 = 1) :
    (-V*b)^2 + (-V*b+a)^2 = V^2 := by
  field_simp at e
  linear_combination e

theorem sliding_nullTrack (hm : 0 < m) (hi : 2 * m * (√2 + 1) ≤ V) :
    ∃ γ : ℝ → Spacetime, NullTrack (rotatedPair m 0) γ ∧ ∀ s, pathSpeed γ s = V := by
  have a : 0 < 2*m := by positivity
  have hv : 0 < V := lt_of_lt_of_le (by positivity) hi
  let p := fun θ => 2 * m * (√2+cos θ)/V
  have h (θ) : 0 ≤ p θ ∧ p θ ≤ 1 := by
    refine ⟨(div_pos (mul_pos a (tiltedCircle_radius θ)) hv).le,?_⟩
    unfold p
    rw [div_le_iff₀ hv,one_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right (cos_le_one θ) _) a.le).trans hi
  obtain ⟨u,_,d⟩ := slideRate_curve (f := p) (by unfold p; fun_prop) h V
  refine ⟨_,swept_nullTrack m (show Differentiable ℝ u from fun s => (d s).differentiableAt),
    fun r => ?_⟩
  apply (sq_eq_sq₀ (show 0 ≤ pathSpeed (fun s => sweptCircle (2*m) (u s) s) r from
    norm_nonneg _) hv.le).mp
  rw [sweptCircle_speed_sq (2*m) (d r)]
  exact speed_conversion hv.ne' (slideRate_data (h (u r)).1 (h (u r)).2).2.2

theorem rotated_zero_all_speeds (hm : 0 < m) (h : 2 * m * (√2 - 1) ≤ V) :
    ∃ γ : ℝ → Spacetime, NullTrack (rotatedPair m 0) γ ∧ ∀ s, pathSpeed γ s = V := by
  rcases le_total V (2 * m * (√2 + 1)) with h'|h'
  · exact horizontal_nullTrack hm h h'
  exact sliding_nullTrack hm h'

/-!
## Launching two paths together

At a common launch the pattern and the actual current can both
have speed one. They meet again exactly at full turns of the
pattern. They are already separated at a half turn, even though
the current tracer has returned to its initial spatial position.
-/

theorem tiltedTrace_speed (hm : m ≠ 0) (θ t : ℝ) :
    pathSpeed (tiltedTrace m θ) t = |cos (2*m*t)| :=
  pathSpeed_hopf (tiltedTrace_deriv hm θ t)

theorem tiltedTrace_stop (hm : 0 < m) (θ : ℝ) :
    FirstStop (tiltedTrace m θ) 0 (π/(4*m)) ∧
      pathTravel (tiltedTrace m θ) 0 (π/(4*m)) = 1/(2*m) := by
  have v (s) : pathSpeed (tiltedTrace m θ) s = |cos (2*m*(s-0))| := by
    rw [sub_zero,tiltedTrace_speed hm.ne']
  have p := cosine_first_stop hm v
  simpa only [zero_add] using And.intro p (cosine_stop_travel hm v p)

theorem sweptCircle_ratio (ω θ t : ℝ) :
    hopfRatio (sweptCircle ω θ t) = -helixPhase (-ω) t := by
  obtain ⟨φ,b,e⟩ := sweptCircle_level θ
  rw [e,(levelRing_projection (tiltedCircle_radius θ) (-sin θ) ω φ t).2.2,b,
    ringPoint,neg_one_mul]

theorem tiltedTrace_meets (m θ t : ℝ) :
    tiltedTrace m θ t = sweptCircle (2*m) θ t ↔ cos (2*m*t) = 1 ∧ sin (2*m*t) = 0 := by
  constructor
  · intro h
    have p := congrArg hopfRatio h
    rw [tiltedTrace,tiltedCircle_ratio,sweptCircle_ratio,neg_inj,helixPhase,neg_mul] at p
    have a := congrArg Complex.re p
    have b := congrArg Complex.im p
    rw [Complex.one_re,Complex.exp_ofReal_mul_I_re,cos_neg] at a
    rw [Complex.one_im,Complex.exp_ofReal_mul_I_im,sin_neg] at b
    exact ⟨a.symm,by linarith⟩
  rintro ⟨a,b⟩
  simp [tiltedTrace,sweptCircle,tiltedCircle,a,b]

theorem tiltedTrace_separated (hm : m ≠ 0) (θ : ℝ) :
    tiltedTrace m θ (π/(2*m)) ≠ sweptCircle (2*m) θ (π/(2*m)) := by
  rw [Ne,tiltedTrace_meets,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hm),cos_pi]
  norm_num

theorem tiltedTrace_angle (hm : 0 < m) (e : 2 * m * (√2 + cos θ) = 1) :
    (∀ s, pathSpeed (sweptCircle (2*m) θ) s = 1) ∧
    pathSpeed (tiltedTrace m θ) 0 = 1 ∧
    (∑ i : Fin 3, deriv (tiltedTrace m θ) 0 i.succ * deriv (sweptCircle (2*m) θ) 0 i.succ)
      = 1/√2 := by
  refine ⟨fun s => ?_,by simp [tiltedTrace_speed hm.ne'],?_⟩
  · rw [(tilted_launch m θ).2,abs_of_pos (by positivity),e]
  obtain ⟨φ,_,l⟩ := sweptCircle_level θ
  have y : (√2+cos θ)*(2*m) = 1 := by rw [mul_comm,e]
  have v := tiltedCircle_den θ 0
  rw [← sweptCircle_start (2*m),l,levelRing_den] at v
  rw [(tiltedTrace_deriv hm.ne' θ 0).deriv,tiltedTrace_start,← sweptCircle_start (2*m),
    l,(levelRing_deriv y _ _ _).deriv,levelRing_dot,v,mul_zero,cos_zero]
  have p := tiltedCircle_radius θ
  field_simp

end Zitter.SelfField
