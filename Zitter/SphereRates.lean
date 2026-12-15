/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PhaseRigidity

/-!
# Splitting the spherical tracks

A constant radius and a constant spatial speed suffice. Either
the mixing is diagonal or antidiagonal and the second coordinate
is fixed, or the radius is one and the two phases counterrotate
at the mass rate. No periodicity of the path is assumed.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {γ : ℝ → Spacetime} {m V R s t r ω : ℝ}
variable {a b c d u v z : ℂ} {U W : ℝ → ℂ}

theorem unitary_inverse_u (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (x : Spacetime) :
    hopfU x = star a * hopfLinear a b x + star c * hopfLinear c d x := by
  obtain ⟨p,_,q⟩ := unitary_columns.mp mix
  unfold hopfLinear
  linear_combination -hopfU x * p - hopfV x * q

private theorem phase_weight (d : ∀ t, HasDerivAt U (↑ω * Complex.I * U t) t) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun t => z * U t) (↑ω * Complex.I * (z * U s)) s := by
  convert (d s).const_mul z using 1
  ring

theorem sphere_rate_split (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (shell : ∀ s, lossDen (γ s) = R) (speed : ∀ s, pathSpeed γ s = V) (hm : 0 < m) :
    (b*d = 0 ∧ ∀ s, hopfV (γ s) = hopfV (γ 0)) ∨
    (R = 2 ∧ V = m ∧ ∀ s, HasDerivAt (fun t => hopfLinear a b (γ t))
        (↑m * Complex.I * hopfLinear a b (γ s)) s ∧
      HasDerivAt (fun t => hopfLinear c d (γ t))
        (↑(-m) * Complex.I * hopfLinear c d (γ s)) s) := by
  obtain ⟨l,y,g⟩ := unitary_constant_rates mix path shell speed
  have e (s) : (star b * hopfLinear a b (γ s)).re +
      (star d * hopfLinear c d (γ s)).re = 2/R-1 := by
    rw [← Complex.add_re,← unitary_inverse_v mix,← shell s,← hopf_scale]
    ring
  have p := phase_weight (fun s => (g s).1) (star b)
  have q := phase_weight (fun s => (g s).2) (star d)
  rcases phase_split p q e (by linarith) with ⟨w,u⟩|⟨w,u⟩
  · left
    refine ⟨?_,fun s => ?_⟩
    · have a0 := unitary_null_values mix (path.2 0).2
      have nz {v : ℂ} (k : ‖v‖ ^ 2 = 1 / 2) : v ≠ 0 := by
        intro h
        norm_num [h] at k
      simpa [mul_eq_zero,nz a0.1,nz a0.2.1] using w
    rw [unitary_inverse_v mix,unitary_inverse_v mix (γ 0)]
    exact u s
  right
  have z : R ≠ 0 := (shell 0 ▸ lossDen_pos (γ 0) : 0 < R).ne'
  have b : R = 2 := by rw [sub_eq_zero,div_eq_iff z,one_mul] at u; exact u.symm
  have f : l = m := by linarith
  have v : 0 ≤ V := (speed 0) ▸ (show 0 ≤ pathSpeed γ 0 from norm_nonneg _)
  refine ⟨b,(sq_eq_sq₀ v hm.le).mp ?_,fun s => ?_⟩
  · rw [b,f] at y
    nlinarith
  rw [f,show m-2*m = -m by ring] at g
  exact g s

/-!
## The horizontal case on an arbitrary sphere

For a diagonal or antidiagonal mixing, the fixed second
coordinate and a rotating first coordinate give precisely
a horizontal circle on the torus from the winding test.
-/

theorem level_from_hopf (time : ∀ s, γ s 0 = s)
    (fixed : ∀ s, hopfV (γ s) = hopfV (γ 0))
    (turn : ∀ s, hopfU (γ s) = hopfU (γ 0) * helixPhase ω s) :
    let u := hopfU (γ 0)
    let v := hopfV (γ 0)
    γ = levelRing (‖u‖/(1+v.re)) (v.im/(1+v.re)) ω u.arg := by
  intro u v
  funext s
  have w := hopfPoint_inverse (γ s)
  rw [time,fixed s,turn s,← Complex.norm_mul_exp_arg_mul_I (hopfU (γ 0)),
    helixPhase,mul_assoc,← Complex.exp_add,← add_mul,← Complex.ofReal_add,add_comm _ (ω*s)] at w
  rw [← w]
  simp only [hopfPoint,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,mul_div_right_comm]
  rfl

theorem pure_latitude (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (pureMix : b * d = 0) (fixed : ∀ s, hopfV (γ s) = hopfV (γ 0))
    (speed : ∀ s, pathSpeed γ s = V) (hm : 0 < m) :
    ∃ ρ h ω φ : ℝ, 0 < ρ ∧ (ρ-√2)^2+h^2 = 1 ∧ (ω = 2*m ∨ ω = -(2*m)) ∧
      V = 2*m*ρ ∧ γ = levelRing ρ h ω φ := by
  have nz : star b*d = 0 := by rcases mul_eq_zero.mp pureMix with e|e <;> simp [e]
  obtain ⟨_,_,k⟩ := unitary_track_chart mix path
  have w := k 0
  rw [nz,mul_zero,massTurn,zero_mul,Complex.zero_re,add_zero] at w
  have h : ‖hopfU (γ 0)‖ = ‖hopfV (γ 0)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [hopf_coordinates (γ 0)]
  have a : 0 < ‖hopfU (γ 0)‖ := by rw [h];nlinarith [norm_nonneg (hopfV (γ 0))]
  have y : 0 < 1 + (hopfV (γ 0)).re := by rw [hopf_scale]; exact div_pos two_pos (lossDen_pos _)
  have r := div_pos a y
  obtain ⟨ω,l,f⟩ := unitary_pure_turn mix path pureMix fixed
  have j := level_from_hopf (fun s => (path.2 s).1) fixed f
  refine ⟨_,_,ω,_,r,?_,l,?_,j⟩
  · have e := (levelRing_projection r ((hopfV (γ 0)).im/(1+(hopfV (γ 0)).re))
      ω (hopfU (γ 0)).arg 0).2.2
    rw [ringPoint_zero,← j] at e
    rw [← levelRatio_torus r _ (hopfU (γ 0)).arg,← e,hopfRatio,norm_div,← h,div_self a.ne']
  conv_lhs => rw [← speed 0,j,(levelRing_signed_speed _ _ _ _).2,abs_mul,abs_of_pos r]
  have p : 0 < 2*m := by positivity
  have a0 : |ω| = 2*m := by
    rcases l with v|v
    · rw [v,abs_of_pos p]
    rw [v,abs_neg,abs_of_pos p]
  rw [a0,mul_comm]

end Zitter.SelfField
