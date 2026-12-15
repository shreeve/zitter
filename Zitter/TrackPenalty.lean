/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TrackArgument

/-!
# Four equally spaced phases

Pair readings half a cycle apart. Their squared moduli add to
one, so the sum of the moduli falls short of its maximum by an
explicit amount. A second pair in quadrature removes the starting
phase and leaves a penalty depending only on the mixing.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {γ : ℝ → Spacetime} {m V : ℝ} {a b c d z : ℂ}

theorem chart_pair_gap {a b x : ℝ} (h : a ^ 2 = 1 / 2 + x) (k : b ^ 2 = 1 / 2 - x) :
    √2 * (a+b) + x^2 ≤ 2 := by
  have e : 2 - (√2 * (a+b) + x^2) =
      (√2-a-b)^2/2 + ((a-b)^2)^2/4 := by
    linear_combination -(sq_sqrt (by norm_num : (0:ℝ) ≤ 2))/2 -
      (1+(a-b)^2/2)*(h+k) + (a^2-b^2+2*x)/4*(h-k)
  exact sub_nonneg.mp (e.symm ▸ show 0 ≤ (√2-a-b)^2/2 + ((a-b)^2)^2/4 by positivity)

private theorem chart_pair {η : ℝ → ℂ}
    (e : ∀ s, ‖η s‖ ^ 2 = 1 / 2 + (massTurn z m s).re)
    (hm : m ≠ 0) (s : ℝ) :
    √2 * ((η s).re + (η (s+π/(2*m))).re) + (massTurn z m s).re^2 ≤ 2 := by
  have k := e (s+π/(2*m))
  rw [massTurn_half hm,Complex.neg_re,← sub_eq_add_neg] at k
  have h := add_le_add (Complex.re_le_norm (η s)) (Complex.re_le_norm (η (s+π/(2*m))))
  exact (add_le_add_left (mul_le_mul_of_nonneg_left h (sqrt_nonneg 2)) _).trans
    (chart_pair_gap (e s) k)

theorem unitary_four_phases (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ) (hm : m ≠ 0) (s : ℝ) :
    let Y := fun r => (hopfV (γ r)).re
    let p := π/(2*m)
    let q := π/(4*m)
    √2 * (Y s + Y (s+p) + (Y (s+q) + Y (s+q+p))) + ‖b*d‖^2 ≤ 4 := by
  intro Y p q
  obtain ⟨ε,k,w⟩ := unitary_track_chart mix path
  let z := ε * (star b * d)
  have hz : ‖z‖ = ‖b*d‖ := by
    rcases k with e|e <;> simp [z,e]
  have a := chart_pair (η := fun s => hopfV (γ s)) (z := z) w hm s
  have f := chart_pair (η := fun s => hopfV (γ s)) (z := z) w hm (s+π/(4*m))
  rw [massTurn_quarter hm,Complex.mul_I_re,neg_sq] at f
  have n := massTurn_norm z m s
  rw [hz] at n
  rw [← n,Complex.sq_norm,Complex.normSq_apply]
  unfold Y p q
  linarith

/-!
## Angular cost of a speed cap

Any one of the two oriented phase rates bounds the residual
rate of the other phase. Average the chosen bounded argument
over four successive quarter turns to remove the initial phase.
-/

private theorem phase_floor {l D v : ℝ}
    (e : l ^ 2 / 2 + (l - 2 * m) ^ 2 / 2 = D ^ 2 * v ^ 2)
    (h : 0 ≤ D) (p : 0 ≤ v) (w : v ≤ V) :
    2*m - √2 * D * V ≤ l := by
  have k : |2*m-l| ≤ √2 * D * V := by
    apply le_trans (b := √2 * D * v) _ (mul_le_mul_of_nonneg_left w (by positivity))
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,mul_pow,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [sq_nonneg l]
  linarith [le_abs_self (2*m-l)]

theorem unitary_argument_floor (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) (slow : V < m) :
    ∃ A : ℝ → ℝ, Differentiable ℝ A ∧ (∀ s, |A s| ≤ π) ∧ ∀ s,
      2*m - √2 * (1+(hopfV (γ s)).re) * V ≤ deriv A s ∧
      (b*d = 0 → √2 * (hopfV (γ s)).re = cos (A s)) := by
  obtain ⟨A,bound,e⟩ := unitary_track_argument mix path (fun s => (cap s).trans_lt slow)
  refine ⟨A,fun s => ?_,bound,fun s => ?_⟩
  · obtain ⟨_,p,_⟩ := e s
    exact p.differentiableAt
  obtain ⟨l,k,h,f⟩ := e s
  have a : 0 ≤ 1 + (hopfV (γ s)).re := by
    rw [hopf_scale]
    exact div_nonneg zero_le_two (lossDen_pos _).le
  rw [k.deriv]
  exact ⟨phase_floor h a (norm_nonneg _) (cap s),f⟩

private theorem four_shift {A : ℝ → ℝ} (d : Differentiable ℝ A)
    (w : ∀ s, |A s| ≤ π) (p q : ℝ) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ s, |f s| ≤ π) ∧
      ∀ s, 4 * deriv f s = deriv A s + deriv A (s+p) + (deriv A (s+q) + deriv A (s+q+p)) := by
  let f := fun s => (A s + A (s+p) + (A (s+q) + A (s+q+p))) / 4
  have h (s) : HasDerivAt f
      ((deriv A s + deriv A (s+p) + (deriv A (s+q) + deriv A (s+q+p)))/4) s := by
    have y (t) : HasDerivAt (fun r => A r + A (r+p)) (deriv A t + deriv A (t+p)) t :=
      (d t).hasDerivAt.add ((d (t+p)).hasDerivAt.comp_add_const t p)
    exact ((y s).add ((y (s+q)).comp_add_const s q)).div_const 4
  refine ⟨f,fun s => (h s).differentiableAt,fun s => ?_,fun s => ?_⟩
  · unfold f
    rw [abs_le]
    have a := abs_le.mp (w s)
    have b := abs_le.mp (w (s+p))
    have c := abs_le.mp (w (s+q))
    have e := abs_le.mp (w (s+q+p))
    constructor <;> linarith
  rw [(h s).deriv]
  ring

theorem unitary_shift_floor (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) (slow : V < m) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ s, |f s| ≤ π) ∧ ∀ s,
      2*m - (1+√2-‖b*d‖^2/4)*V ≤ deriv f s := by
  have v : 0 ≤ V := le_trans (show 0 ≤ pathSpeed γ 0 from norm_nonneg _) (cap 0)
  obtain ⟨A,p,w,e⟩ := unitary_argument_floor mix path cap slow
  let h := π/(2*m)
  let r := π/(4*m)
  obtain ⟨f,d,u,k⟩ := four_shift p w h r
  refine ⟨f,d,u,fun s => ?_⟩
  have a := unitary_four_phases mix path (v.trans_lt slow).ne' s
  dsimp only at a
  unfold h r at *
  linear_combination ((e s).1+(e (s+π/(2*m))).1+(e (s+π/(4*m))).1+
    (e (s+π/(4*m)+π/(2*m))).1+V*a-k s)/4

/-!
## Global speed obstruction with a mixing penalty

A differentiable angle valued in a bounded interval cannot
increase at a uniformly positive rate indefinitely. Applying
this fact to the four shifted angles gives a necessary condition
on the speed cap without any assumed path geometry.
-/

theorem bounded_drift {f : ℝ → ℝ} {c : ℝ} (d : Differentiable ℝ f)
    (w : ∀ s, |f s| ≤ π)
    (e : ∀ T : ℝ, 0 < T → ∃ r : ℝ, ∀ s ∈ Ioo r (r+T), c ≤ deriv f s) : c ≤ 0 := by
  by_contra! p
  let T := (2*π+1)/c
  have h : 0 < T := by unfold T; positivity
  obtain ⟨r,g⟩ := e T h
  obtain ⟨z,k,b⟩ := exists_deriv_eq_slope f (show r < r + T by linarith)
    d.continuous.continuousOn d.differentiableOn
  have y := g z k
  rw [b,add_sub_cancel_left,le_div_iff₀ h] at y
  have a : c*T = 2*π+1 := mul_div_cancel₀ _ p.ne'
  linarith [(abs_le.mp (w r)).1,(abs_le.mp (w (r+T))).2]

theorem unitary_track_penalty (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) :
    2*m ≤ (1+√2-‖b*d‖^2/4)*V := by
  rcases lt_or_ge V m with h|h
  · obtain ⟨f,p,u,k⟩ := unitary_shift_floor mix path cap h
    exact sub_nonpos.mp (bounded_drift p u (fun _ _ => ⟨0,fun s _ => k s⟩))
  have y := unitary_second_column mix
  have u : ‖b*d‖ ≤ 1/2 := by
    rw [norm_mul]
    nlinarith [sq_nonneg (‖b‖-‖d‖)]
  have c : (2:ℝ) ≤ 1+√2-‖b*d‖^2/4 := by
    have a : 5/4 ≤ √2 := by
      nlinarith [sqrt_nonneg 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) u 2]
  have v : 0 ≤ V := le_trans (show 0 ≤ pathSpeed γ 0 from norm_nonneg _) (cap 0)
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans (mul_le_mul_of_nonneg_right c v)

theorem unitary_track_bound (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) :
    2*m ≤ (1+√2)*V := by
  have v : 0 ≤ V := le_trans (show 0 ≤ pathSpeed γ 0 from norm_nonneg _) (cap 0)
  linarith [unitary_track_penalty mix path cap,mul_nonneg (sq_nonneg ‖b*d‖) v]

theorem unitary_track_extreme (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) (hm : 0 < m) (e : 2 * m = (1 + √2) * V) :
    b * d = 0 ∧ V < m := by
  have p : 0 < V := pos_of_mul_pos_right (by rw [← e]; positivity : 0 < (1+√2)*V) (by positivity)
  have y := unitary_track_penalty mix path cap
  have k : 1 < √2 := by
    nlinarith [sqrt_nonneg 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨?_,by linarith [mul_lt_mul_of_pos_right k p]⟩
  by_contra u
  linarith [mul_pos (sq_pos_of_pos (norm_pos_iff.mpr u)) p]

end Zitter.SelfField
