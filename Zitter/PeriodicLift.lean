/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PeriodicPhase

/-!
# Realizing every initial phase rate by a periodic track

A unitary change of coordinates carries the one missing
point of the sphere to (-b,-d). One of the two coordinates
at the initial event differs from that point. We protect it
while advancing the relative phase. The resulting spatial
track is analytic for all time, even for an axial event.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {m t l s : ℝ} {x : Spacetime} {a b c d u v : ℂ}
variable {U W : ℝ → ℂ} {γ δ : ℝ → Spacetime}

theorem unitary_misses_pole (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (x : Spacetime) :
    hopfLinear a b x ≠ -b ∨ hopfLinear c d x ≠ -d := by
  by_contra! h
  have e := unitary_inverse_v mix x
  rw [h.1,h.2,mul_neg,mul_neg,← neg_add,(unitary_columns.mp mix).2.1] at e
  have z := hopf_scale x
  rw [e,Complex.neg_re,Complex.one_re] at z
  have p := lossDen_pos x
  linarith [show 0 < 2 / lossDen x by positivity]

private theorem unmix_pair (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u v : ℂ) :
    let A := star a * u + star c * v
    let B := star b * u + star d * v
    a * A + b * B = u ∧ c * A + d * B = v := by
  intro A B
  obtain ⟨p,q,r⟩ := unitary_rows mix
  have w : star c * a + star d * b = 0 := by
    simpa only [star_add,star_mul,star_star,star_zero] using congrArg star r
  unfold A B
  exact ⟨by linear_combination u*p + v*w,by linear_combination u*r + v*q⟩

private theorem unmix_den (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) (pole : u ≠ -b ∨ v ≠ -d) :
    let A := star a * u + star c * v
    let B := star b * u + star d * v
    ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1 ∧ 1 + B.re ≠ 0 := by
  intro A B
  obtain ⟨p,q⟩ : a * A + b * B = u ∧ c * A + d * B = v := unmix_pair mix u v
  have e := (unitary_preserves_pair mix A B).symm
  rw [p,q,h] at e
  refine ⟨e,fun z => ?_⟩
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at e
  have r : B.re = -1 := by linarith
  rw [r] at e
  have a0 : A = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]
      nlinarith [sq_nonneg A.im,sq_nonneg B.im]
    rw [Complex.zero_im]
    nlinarith [sq_nonneg A.re,sq_nonneg B.im]
  have b0 : B = -1 := by
    apply Complex.ext r
    rw [Complex.neg_im,Complex.one_im]
    nlinarith [sq_nonneg A.re,sq_nonneg A.im]
  simp only [a0,b0,mul_zero,zero_add,mul_neg,mul_one] at p q
  exact pole.elim (· p.symm) (· q.symm)

private theorem point_analytic (f : AnalyticOnNhd ℝ U univ) (g : AnalyticOnNhd ℝ W univ)
    (h : ∀ t, 1 + (W t).re ≠ 0) :
    AnalyticOnNhd ℝ (fun t => hopfPoint t (U t) (W t)) univ := by
  intro t ht
  have k : AnalyticAt ℝ (fun s => 1 + (W s).re) t :=
    analyticAt_const.add ((Complex.reCLM.analyticAt _).comp (g _ ht))
  refine AnalyticAt.pi (f := fun i t => hopfPoint t (U t) (W t) i) fun i => ?_
  fin_cases i
  · exact analyticAt_id
  · exact ((Complex.reCLM.analyticAt _).comp (f _ ht)).div k (h t)
  · exact ((Complex.imCLM.analyticAt _).comp (f _ ht)).div k (h t)
  exact ((Complex.imCLM.analyticAt _).comp (g _ ht)).div k (h t)

/-- A path of nonzero null readings, analytic in coordinate time,
whose spatial part repeats after one cycle of the relative phase.
The period is signed when m is negative. No speed cap is imposed. -/
structure RepeatingTrack (m : ℝ) (ψ : Spacetime → Fin 4 → ℂ) (γ : ℝ → Spacetime) : Prop where
  mass : m ≠ 0
  track : NullTrack ψ γ
  analytic : AnalyticOnNhd ℝ γ univ
  period : ∀ t (i : Fin 3), γ (t + π / m) i.succ = γ t i.succ

theorem unitary_periodic_lift (hm : m ≠ 0) (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (spot : NullAt (hopfMix m a b c d) x) (l : ℝ) :
    ∃ γ, RepeatingTrack m (hopfMix m a b c d) γ ∧ γ (x 0) = x ∧
      HasDerivAt (fun r => hopfLinear a b (γ r)) (↑l * Complex.I * hopfLinear a b x) (x 0) ∧
      HasDerivAt (fun r => hopfLinear c d (γ r))
        (↑(l - 2 * m) * Complex.I * hopfLinear c d x) (x 0) := by
  obtain ⟨r,k,h⟩ := unitary_null_values mix spot
  obtain ⟨ε,e,lock⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      hopfLinear c d x * helixPhase (2 * m) (x 0) = ε * hopfLinear a b x := by
    rcases h with p|p
    · exact ⟨1,.inl rfl,by rw [one_mul];exact p⟩
    exact ⟨-1,.inr rfl,by rw [neg_one_mul];exact p⟩
  obtain ⟨U,W,f,g,p,q,u,v,j,y,n⟩ :=
    phase_pair_avoiding_pole hm l e lock (unitary_misses_pole mix x)
  let A := fun t => star a * U t + star c * W t
  let B := fun t => star b * U t + star d * W t
  let γ := fun t => hopfPoint t (A t) (B t)
  have w (t) : ‖A t‖ ^ 2 + ‖B t‖ ^ 2 = 1 ∧ 1 + (B t).re ≠ 0 :=
    unmix_den mix (by rw [(n t).1,(n t).2.1,r,k];norm_num) (n t).2.2.2
  have ana : AnalyticOnNhd ℝ γ univ :=
    point_analytic ((analyticOnNhd_const.mul f).add (analyticOnNhd_const.mul g))
      ((analyticOnNhd_const.mul f).add (analyticOnNhd_const.mul g)) fun t => (w t).2
  have coord (t) : hopfLinear a b (γ t) = U t ∧ hopfLinear c d (γ t) = W t := by
    obtain ⟨a1,a2⟩ : hopfU (γ t) = A t ∧ hopfV (γ t) = B t :=
      hopfPoint_coordinates_of_ne (w t).2 (w t).1 t
    simp only [hopfLinear,a1,a2]
    exact unmix_pair mix (U t) (W t)
  refine ⟨γ,⟨hm,⟨fun t => (ana t (mem_univ _)).differentiableAt,fun t => ?_⟩,ana,
    fun t i => ?_⟩,?_,?_,?_⟩
  · have time : γ t 0 = t := rfl
    refine ⟨time,(unitary_null_iff mix m _).mpr ?_⟩
    rw [time,(coord t).1,(coord t).2]
    change W t * helixPhase (2*m) t = U t ∨ W t * helixPhase (2*m) t = -U t
    rw [(n t).2.2.1]
    rcases e with rfl|rfl <;> simp
  · unfold γ A B
    rw [p t,q t]
    fin_cases i <;> rfl
  · unfold γ A B
    rw [u,v,← unitary_inverse_u mix x,← unitary_inverse_v mix x,hopfPoint_inverse]
  · rwa [show (fun t => hopfLinear a b (γ t)) = U from funext fun t => (coord t).1]
  rwa [show (fun t => hopfLinear c d (γ t)) = W from funext fun t => (coord t).2]

end Zitter.SelfField
