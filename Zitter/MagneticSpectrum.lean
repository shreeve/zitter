/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.EllipseSpectrum

/-!
# Uniform magnetic strength along an orbit

A positive inverse length r converts the mass into the
dimensionless number m/r. Along a light-speed track, the
magnitude of the magnetic field can remain constant at
only two multiples of the critical field.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {s r J : ℝ}

theorem scaled_sphere_spectrum (hr : 0 < r) (hm : 0 < m) (q g R V : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
      DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ ∧
      (∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, NullTrack ψ γ ∧ (∀ s, lossDen (r • γ s) = R) ∧ ∀ s, pathSpeed γ s = V) ↔
      q ≠ 0 ∧ |g| = 5 ∧
        ((4-2*√2 ≤ R ∧ R ≤ 4+2*√2 ∧ √2*V = m/r*R) ∨ (R = 2 ∧ V = m/r)) := by
  rw [← round_sphere_spectrum (div_pos hm hr)]
  constructor
  · rintro ⟨ψ,w,e,z,c,γ,p,f,k⟩
    obtain ⟨φ,y,d,j,u,δ,n,a,b⟩ := dilate_round_track (inv_pos.mpr hr) e w z c p
    rw [dilatePotential_comp,inv_mul_cancel₀ hr.ne',dilatePotential_one] at d j
    rw [inv_mul_eq_div] at d
    exact ⟨φ,y,d,j,u,δ,n,fun t => by rw [a,inv_inv,f],fun t => (b t).trans (k _)⟩
  rintro ⟨ψ,w,e,z,c,γ,p,f,k⟩
  obtain ⟨φ,y,d,j,u,δ,n,a,b⟩ := dilate_round_track hr e w z c p
  rw [mul_div_cancel₀ _ hr.ne'] at d
  exact ⟨φ,y,d,j,u,δ,n,fun t => by rw [a,smul_inv_smul₀ hr.ne',f],fun t => (b t).trans (k _)⟩

theorem scaled_hopf_size (hq : q ≠ 0) (hg : |g| = 5) (r : ℝ) (x : Spacetime) :
    radius3 (chargeMagnetic q (dilatePotential r (hopfPotential q g)) x) =
      20*r^2/lossDen (r • x)^2 := by
  rw [dilate_chargeMagnetic ((hopfPotential_smooth hq _).differentiable (by decide)),
    radius3_smul,abs_of_nonneg (sq_nonneg r),chargeMagnetic_size hq,hg]
  ring

private theorem sphere_by_field (hr : 0 < r) (hq : q ≠ 0) (hg : |g| = 5)
    (b : ∀ s, radius3 (chargeMagnetic q (dilatePotential r (hopfPotential q g)) (γ s)) = J) :
    ∃ R : ℝ, 0 < R ∧ J = 20*r^2/R^2 ∧ ∀ s, lossDen (r • γ s) = R := by
  simp only [scaled_hopf_size hq hg] at b
  refine ⟨_,lossDen_pos (r • γ 0),(b 0).symm,fun t => ?_⟩
  have u := lossDen_pos (r • γ 0)
  have v := lossDen_pos (r • γ t)
  have e := (div_eq_div_iff (sq_pos_of_pos v).ne' (sq_pos_of_pos u).ne').mp
    ((b t).trans (b 0).symm)
  exact (sq_eq_sq₀ v.le u.le).mp (mul_left_cancel₀ (by positivity : 20*r^2 ≠ 0) e.symm)


private theorem field_levels (hr : 0 < r) (hm : 0 < m) (J : ℝ) :
    (∃ R : ℝ, 0 < R ∧ J = 20*r^2/R^2 ∧
      ((4-2*√2 ≤ R ∧ R ≤ 4+2*√2 ∧ √2*1 = m/r*R) ∨ (R = 2 ∧ 1 = m/r))) ↔
      (((√2-1)/2 ≤ m/r ∧ m/r ≤ (√2+1)/2 ∧ J = 10*m^2) ∨ (m = r ∧ J = 5*m^2)) := by
  have y : 0 < 2*(m/r) := by positivity
  have l : (√2-1)/2 ≤ m/r ∧ m/r ≤ (√2+1)/2 ↔
      ∃ h : ℝ, (1/(2*(m/r))-√2)^2+h^2 = 1 := by
    rw [torus_heights,torus_reciprocal y,div_le_iff₀ zero_lt_two,
      le_div_iff₀ zero_lt_two,mul_comm (m/r) 2]
  have w : 20*r^2 / (2*√2*(1/(2*(m/r))))^2 = 10*m^2 := by
    rw [mul_pow (2*√2),mul_pow (2:ℝ),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    ring
  simp only [← torus_sphere_iff]
  constructor
  · rintro ⟨R,_,rfl,⟨ρ,h,_,t,rfl,f⟩|⟨rfl,f⟩⟩
    · have a : 1/(2*(m/r)) = ρ := by rw [div_eq_iff y.ne',mul_comm]; exact f
      rw [← a] at t ⊢
      exact .inl ⟨(l.mpr ⟨h,t⟩).1,(l.mpr ⟨h,t⟩).2,w⟩
    have a : m = r := (div_eq_one_iff_eq hr.ne').mp f.symm
    exact .inr ⟨a,by rw [a]; ring⟩
  rintro (⟨b,c,rfl⟩|⟨rfl,rfl⟩)
  · obtain ⟨h,t⟩ := l.mp ⟨b,c⟩
    exact ⟨_,by positivity,w.symm,.inl ⟨_,h,by positivity,t,rfl,(mul_div_cancel₀ _ y.ne').symm⟩⟩
  exact ⟨2,by norm_num,by ring,.inr ⟨rfl,(div_self hm.ne').symm⟩⟩

theorem scaled_light_field_spectrum (hr : 0 < r) (hm : 0 < m) (q g J : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
      DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ ∧
      (∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, NullTrack ψ γ ∧ (∀ s, pathSpeed γ s = 1) ∧
        ∀ s, radius3 (chargeMagnetic q (dilatePotential r (hopfPotential q g)) (γ s)) = J) ↔
      q ≠ 0 ∧ |g| = 5 ∧
        (((√2-1)/2 ≤ m/r ∧ m/r ≤ (√2+1)/2 ∧ J = 10*m^2) ∨ (m = r ∧ J = 5*m^2)) := by
  rw [← field_levels hr hm]
  constructor
  · rintro ⟨ψ,w,e,z,c,γ,p,k,b⟩
    obtain ⟨P,a⟩ := scaled_shell_zero hr (c 0).2
    obtain ⟨hq,hg,_⟩ := scaled_track_bound hr hm e w z
      ((c 0).1.trans_ne one_ne_zero) a p (fun s => (k s).le)
    obtain ⟨R,y,f,h⟩ := sphere_by_field hr hq hg b
    have j := (scaled_sphere_spectrum hr hm q g R 1).mp ⟨ψ,w,e,z,c,γ,p,h,k⟩
    exact ⟨hq,hg,R,y,f,j.2.2⟩
  rintro ⟨hq,hg,R,_,rfl,l⟩
  obtain ⟨ψ,w,e,z,c,γ,p,h,k⟩ := (scaled_sphere_spectrum hr hm q g R 1).mpr ⟨hq,hg,l⟩
  exact ⟨ψ,w,e,z,c,γ,p,k,fun s => by rw [scaled_hopf_size hq hg,h]⟩


theorem round_fixed_projection (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ)
    (speed : ∀ s, pathSpeed γ s = V)
    (fixed : ∀ s, alongCurrent ψ γ s ^ 2 = J) :
    (J = V^2/2 ∧ ∃ ρ h Ω φ : ℝ, 0 < ρ ∧ (ρ-√2)^2+h^2 = 1 ∧
      (Ω = 2*m ∨ Ω = -(2*m)) ∧ γ = levelRing ρ h Ω φ) ∨
    (J = 0 ∧ ∃ φ τ, γ = meridian m φ τ) := by
  have b (s) := round_track_transverse hm.ne' eq hψ zero charge shell path s
  simp only [speed,fixed] at b
  have p (s) : 0 < m * lossDen (γ s) / 2 := by have := lossDen_pos (γ s); positivity
  have w (s) : lossDen (γ s) = lossDen (γ 0) := by
    have e := (sq_eq_sq₀ (p s).le (p 0).le).mp ((b s).symm.trans (b 0))
    exact mul_left_cancel₀ hm.ne' (by linear_combination 2*e)
  rcases round_spherical_tracks hm eq hψ zero charge shell path w speed with
    ⟨_,ρ,h,Ω,φ,y,k,l,r,u⟩|⟨_,z,r,a⟩
  · left
    refine ⟨?_,ρ,h,Ω,φ,y,k,l,u⟩
    have d : lossDen (γ 0) = 2*√2*ρ := by
      rw [u,levelRing_den]
      linear_combination k - sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have a := b 0
    rw [r,d] at a
    rw [r]
    linear_combination -a - (m*ρ)^2*sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have a0 := b 0
  rw [z,← r] at a0
  exact .inr ⟨by linarith,a⟩

end Zitter.SelfField
