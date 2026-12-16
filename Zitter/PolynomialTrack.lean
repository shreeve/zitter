/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SphereSpectrum

/-!
# Analytic continuation on a sampling path

A nonzero mode with one uniform shell has no density nodes.
The two possible signs of the null condition are analytic
along an analytic path. Accumulation is enough to select one
of them globally. This needs no frequency or speed constraint.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {s ω : ℝ} {a b c d : ℂ} {U W : ℝ → ℂ}

private theorem sign_continuation
    (u : AnalyticOnNhd ℝ U univ) (w : AnalyticOnNhd ℝ W univ)
    (e : ∃ᶠ t in 𝓝[≠] s, massTurn (W t) m t = U t ∨ massTurn (W t) m t = -U t) :
    ∀ t, massTurn (W t) m t = U t ∨ massTurn (W t) m t = -U t := by
  have h : AnalyticOnNhd ℝ (fun t => massTurn (W t) m t) univ :=
    w.mul (helixPhase_analytic _)
  rcases frequently_or_distrib.mp e with p|p
  · exact fun t => .inl (congrFun (h.eq_of_frequently_eq u p) t)
  exact fun t => .inr (congrFun (h.eq_of_frequently_eq u.neg p) t)

theorem hopfLinear_analytic_path
    (smooth : ∀ i : Fin 4, AnalyticOnNhd ℝ (fun t => γ t i) univ) (a b : ℂ) :
    AnalyticOnNhd ℝ (fun t => hopfLinear a b (γ t)) univ := by
  intro r hr
  have p (i : Fin 4) : AnalyticAt ℝ (fun t => (γ t i : ℂ)) r :=
    (Complex.ofRealCLM.analyticAt _).comp (smooth i r hr)
  have w : AnalyticAt ℝ (fun t => (lossDen (γ t) : ℂ)) r :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.add
      ((((smooth 1 r hr).pow 2).add ((smooth 2 r hr).pow 2)).add ((smooth 3 r hr).pow 2)))
  have z : AnalyticAt ℝ (fun t => hopfNumerator a b (γ t)) r :=
    analyticAt_const.mul ((analyticAt_const.mul ((p 1).add (analyticAt_const.mul (p 2)))).add
      (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul (p 3)))))
  simp only [hopfLinear_formula]
  exact (z.div w (Complex.ofReal_ne_zero.mpr (lossDen_pos _).ne')).sub analyticAt_const

theorem round_analytic_track
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (clock : ∀ r, γ r 0 = r)
    (smooth : ∀ i : Fin 4, AnalyticOnNhd ℝ (fun t => γ t i) univ)
    (spots : ∃ᶠ r in 𝓝[≠] s, NullAt ψ (γ r)) :
    NullTrack ψ γ := by
  have d : Differentiable ℝ γ := differentiable_pi.mpr
    (fun i r => (smooth i r (mem_univ _)).differentiableAt)
  refine ⟨d,fun r => ⟨clock r,?_⟩⟩
  rcases (round_shell_strength hψ zero charge shell).2 with hg|hg
  · obtain ⟨a,b,h⟩ := three_null_events hg eq hψ zero charge
    simp only [← h,lossWave_NullAt,clock] at spots ⊢
    exact ⟨spots.exists.choose_spec.1,sign_continuation (U := fun _ => a)
      (W := fun _ => b) analyticOnNhd_const analyticOnNhd_const (spots.mono fun _ v => v.2) r⟩
  obtain ⟨a,b,c,d,mix,h,_⟩ := round_five_data hg eq hψ zero charge shell
  simp only [← h,unitary_null_iff mix,clock] at spots ⊢
  exact sign_continuation (hopfLinear_analytic_path smooth a b)
    (hopfLinear_analytic_path smooth c d) spots r

/-!
## The outer Fourier coefficients of a track

Clear negative powers by a common polynomial H. If the spatial
coordinates and 1 + |x|² have polynomial representatives with
that denominator, the square of the representative for 1 + |x|²
is divisible by X to the winding number. In particular its value
at zero must vanish. No assumption about the shape of the path
is needed for this step.
-/

open Polynomial
variable {Lden H A B T : Polynomial ℂ}

private theorem polynomial_phase {K : Polynomial ℂ}
    (hm : 0 < m) (hω : 0 < ω) (ne : Lden.eval 1 ≠ 0)
    (e : ∀ t, (Lden.eval (ringPoint 1 ω t)) ^ 2 * helixPhase (2 * m) t =
      K.eval (ringPoint 1 ω t)) :
    ∃ n : ℕ, 0 < n ∧ 2*m = n*ω ∧ Lden^2 = X^n * K := by
  have u := e 0
  rw [ringPoint_zero,helixPhase_zero,mul_one] at u
  have v := e (0 + 2*π/ω)
  rw [ringPoint_period 1 hω.ne',ringPoint_zero,zero_add,← u] at v
  obtain ⟨n,h,f⟩ := phase_integer hω hm ((mul_left_cancel₀ (pow_ne_zero 2 ne))
    (v.trans (mul_one _).symm))
  refine ⟨n,h,f,Polynomial.eq_of_infinite_eval_eq _ _ ?_⟩
  apply (ringPoint_infinite hω (one_ne_zero : (1:ℂ) ≠ 0)).mono
  rintro w ⟨t,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_mul,eval_pow,eval_X,← e]
  have l := ringPoint_power (z := 1) f t
  rw [one_pow] at l
  linear_combination -(Lden.eval (ringPoint 1 ω t))^2*l

private theorem unitary_track_product (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ) :
    ∃ ε : ℂ, ∀ t, helixPhase (2*m) t =
      ε * hopfLinear a b (γ t) * star (hopfLinear c d (γ t)) := by
  obtain ⟨ε,_,e⟩ := unitary_track_sign mix path
  refine ⟨2*ε,fun t => ?_⟩
  have v := complex_sq_eq (hopfLinear c d (γ t))
  rw [(unitary_null_values mix (path.2 t).2).2.1] at v
  push_cast at v
  have j : hopfLinear c d (γ t)*helixPhase (2*m) t = ε*hopfLinear a b (γ t) := e t
  linear_combination 2*helixPhase (2*m) t*v + 2*star (hopfLinear c d (γ t))*j

private theorem star_numerator (a b : ℂ) (x : Spacetime) :
    (lossDen x : ℂ) * star (hopfLinear a b x) =
      2 * (star a * (x 1 - Complex.I * x 2) + star b * (1 - Complex.I * x 3)) -
        star b * lossDen x := by
  have e := congrArg star (hopfLinear_numerator a b x)
  simpa [hopfNumerator,star_mul',Complex.star_def,sub_eq_add_neg] using e

theorem unitary_track_polynomial (hm : 0 < m) (hω : 0 < ω)
    (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (ne : H.eval 1 ≠ 0)
    (p : ∀ t, Lden.eval (ringPoint 1 ω t) = H.eval (ringPoint 1 ω t) * lossDen (γ t))
    (x : ∀ t, A.eval (ringPoint 1 ω t) = H.eval (ringPoint 1 ω t) * γ t 1)
    (y : ∀ t, B.eval (ringPoint 1 ω t) = H.eval (ringPoint 1 ω t) * γ t 2)
    (z : ∀ t, T.eval (ringPoint 1 ω t) = H.eval (ringPoint 1 ω t) * γ t 3) :
    (∃ n : ℕ, 0 < n ∧ 2*m = n*ω ∧ X^n ∣ Lden^2) ∧ Lden.eval 0 = 0 := by
  have w := p 0
  rw [ringPoint_zero] at w
  have f := w.trans_ne (mul_ne_zero ne (Complex.ofReal_ne_zero.mpr (lossDen_pos _).ne'))
  obtain ⟨ε,e⟩ := unitary_track_product mix path
  let L := fun a b i : ℂ => C 2 * (C a * (A + C i * B) + C b * (H + C i * T)) - C b * Lden
  have l (t : ℝ) : (L a b Complex.I).eval (ringPoint 1 ω t) =
      Lden.eval (ringPoint 1 ω t) * hopfLinear a b (γ t) := by
    simp only [L,eval_mul,eval_sub,eval_add,eval_C,p,x,y,z]
    have j := hopfLinear_numerator a b (γ t)
    unfold hopfNumerator at j
    linear_combination -H.eval (ringPoint 1 ω t)*j
  have r (t : ℝ) : (L (star c) (star d) (-Complex.I)).eval (ringPoint 1 ω t) =
      Lden.eval (ringPoint 1 ω t) * star (hopfLinear c d (γ t)) := by
    simp only [L,eval_mul,eval_sub,eval_add,eval_C,p,x,y,z]
    linear_combination -H.eval (ringPoint 1 ω t)*star_numerator c d (γ t)
  let K := C ε * L a b Complex.I * L (star c) (star d) (-Complex.I)
  have k (t : ℝ) : (Lden.eval (ringPoint 1 ω t)) ^ 2 * helixPhase (2 * m) t =
      K.eval (ringPoint 1 ω t) := by
    rw [e]
    unfold K
    rw [eval_mul,eval_mul,eval_C,l,r]
    ring
  obtain ⟨n,h,g,u⟩ := polynomial_phase hm hω f k
  refine ⟨⟨n,h,g,K,u⟩,sq_eq_zero_iff.mp ?_⟩
  rw [← eval_pow,u,eval_mul,eval_pow,eval_X,zero_pow h.ne',zero_mul]

end Zitter.SelfField
