/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TrackPenalty

/-!
# Rigidity of the extremal speed

At the threshold the bounded angle is monotone. If it
were nonzero, its derivative would be bounded below by
a positive constant in one time direction. Thus the angle
vanishes on the entire line. Both time directions matter.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {γ : ℝ → Spacetime} {m V : ℝ} {a b c d : ℂ}

theorem bounded_angle_zero {A : ℝ → ℝ} (d : Differentiable ℝ A)
    (w : ∀ s, |A s| ≤ π) (p : 0 < V)
    (e : ∀ s, V * (1 - cos (A s)) ≤ deriv A s) (t : ℝ) : A t = 0 := by
  have h : Monotone A := monotone_of_deriv_nonneg d fun s =>
    (mul_nonneg p.le (sub_nonneg.mpr (cos_le_one _))).trans (e s)
  have k : V*(1-cos (A t)) ≤ 0 := by
    apply bounded_drift d w
    intro T _
    have b (s) (le : |A t| ≤ |A s|) : V*(1-cos (A t)) ≤ deriv A s := by
      have a := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (w s) le
      rw [cos_abs,cos_abs] at a
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left a 1) p.le).trans (e s)
    rcases le_total 0 (A t) with u|u
    · refine ⟨t,fun s hs => b s ?_⟩
      rw [abs_of_nonneg u]
      exact (h hs.1.le).trans (le_abs_self _)
    refine ⟨t-T,fun s hs => b s ?_⟩
    have y : s ≤ t := by linarith [hs.2]
    rw [abs_of_nonpos u,abs_of_nonpos ((h y).trans u)]
    exact neg_le_neg (h y)
  have a := abs_le.mp (w t)
  apply (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp
  exact le_antisymm (cos_le_one _) (sub_nonpos.mp (nonpos_of_mul_nonpos_right k p))

theorem unitary_inner_height (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) (hm : 0 < m) (e : 2 * m = (1 + √2) * V) (s : ℝ) :
    hopfV (γ s) = (↑(√2/2) : ℂ) := by
  obtain ⟨y,h⟩ := unitary_track_extreme mix path cap hm e
  obtain ⟨A,dA,w,u⟩ := unitary_argument_floor mix path cap h
  have p : 0 < V := pos_of_mul_pos_right (by rw [← e]; positivity : 0 < (1+√2)*V) (by positivity)
  have a (r) : V * (1 - cos (A r)) ≤ deriv A r := by
    rw [← (u r).2 y]
    linear_combination (u r).1 - e
  have eqn := (u s).2 y
  rw [bounded_angle_zero dA w p a,cos_zero] at eqn
  obtain ⟨ε,_,k⟩ := unitary_track_chart mix path
  have z : star b * d = 0 := by
    rcases mul_eq_zero.mp y with y|y <;> simp [y]
  have j := k s
  rw [z,mul_zero,massTurn,zero_mul,Complex.zero_re,add_zero,
    Complex.sq_norm,Complex.normSq_apply] at j
  have g := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have r : (hopfV (γ s)).re = √2/2 := by
    linear_combination √2/2*eqn - (hopfV (γ s)).re/2*g
  apply Complex.ext
  · exact r
  rw [Complex.ofReal_im]
  nlinarith

/-!
## The unique extremal radius and the two orientations

With vanishing mixing product and constant second coordinate,
the first coordinate rotates uniformly, in one direction for a
diagonal mixing and in the other for an antidiagonal mixing.
-/

private theorem pure_coordinates (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (k : b * d = 0) :
    (b = 0 ∧ c = 0 ∧ a ≠ 0) ∨ (d = 0 ∧ a = 0 ∧ c ≠ 0) := by
  obtain ⟨h,p,q⟩ := unitary_columns.mp mix
  rcases mul_eq_zero.mp k with k|k
  · have e : d ≠ 0 := by intro e; simp [e,k] at p
    have v : c = 0 := by simpa [k,e] using q
    exact .inl ⟨k,v,fun y => by simp [y,v] at h⟩
  have e : b ≠ 0 := by intro e; simp [e,k] at p
  have v : a = 0 := by simpa [k,e] using q
  exact .inr ⟨k,v,fun y => by simp [y,v] at h⟩

theorem unitary_pure_turn (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (k : b * d = 0) (fixed : ∀ s, hopfV (γ s) = hopfV (γ 0)) :
    ∃ ω, (ω = 2*m ∨ ω = -(2*m)) ∧ ∀ s,
      hopfU (γ s) = hopfU (γ 0) * helixPhase ω s := by
  obtain ⟨ε,l,p⟩ := unitary_track_sign mix path
  have h : ε ≠ 0 := by rcases l with l|l <;> simp [l]
  have z := p 0
  simp only [massTurn,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at z
  rcases pure_coordinates mix k with ⟨e,f,r⟩|⟨e,f,r⟩
  · refine ⟨2*m,.inl rfl,fun s => ?_⟩
    have g := p s
    simp only [massTurn,hopfLinear,e,f,zero_mul,add_zero,zero_add] at z g
    rw [fixed s,z] at g
    apply mul_left_cancel₀ (mul_ne_zero h r)
    rw [helixPhase]
    linear_combination -g
  refine ⟨-(2*m),.inr rfl,fun s => ?_⟩
  have g := p s
  simp only [massTurn,hopfLinear,e,f,zero_mul,add_zero,zero_add] at z g
  rw [fixed s,← z] at g
  rw [helixPhase_neg,← div_eq_mul_inv,eq_div_iff (helixPhase_ne _ _)]
  apply mul_left_cancel₀ r
  rw [← mul_assoc,helixPhase]
  exact g

private theorem inner_coordinates {ω : ℝ} (time : ∀ s, γ s 0 = s)
    (fixed : ∀ s, hopfV (γ s) = (↑(√2 / 2) : ℂ))
    (turn : ∀ s, hopfU (γ s) = hopfU (γ 0) * helixPhase ω s) :
    γ = levelRing (√2-1) 0 ω (hopfU (γ 0)).arg := by
  have k := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have a := hopf_coordinates (γ 0)
  rw [fixed,Complex.norm_real,Real.norm_eq_abs,sq_abs] at a
  have b : ‖hopfU (γ 0)‖ = √2 / 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith
  funext s
  have v := hopfPoint_inverse (γ s)
  rw [time,fixed,turn s,← Complex.norm_mul_exp_arg_mul_I (hopfU (γ 0)),b,
    helixPhase,mul_assoc,← Complex.exp_add,← add_mul,← Complex.ofReal_add,add_comm _ (ω*s)] at v
  rw [← v]
  have p (t : ℝ) : √2 / 2*t/(1+√2 / 2) = (√2-1)*t := by
    field_simp
    linear_combination -t*k
  simp only [hopfPoint,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,zero_div,p]
  rfl

theorem unitary_inner_circle (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) (hm : 0 < m) (e : 2 * m = (1 + √2) * V) :
    ∃ ω φ, (ω = 2*m ∨ ω = -(2*m)) ∧ γ = levelRing (√2-1) 0 ω φ := by
  have y := unitary_inner_height mix path cap hm e
  obtain ⟨ω,l,w⟩ := unitary_pure_turn mix path (unitary_track_extreme mix path cap hm e).1
    (fun s => (y s).trans (y 0).symm)
  exact ⟨ω,_,l,inner_coordinates (fun s => (path.2 s).1) y w⟩

end Zitter.SelfField
