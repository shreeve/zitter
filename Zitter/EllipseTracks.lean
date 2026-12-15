/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Ellipse

/-!
# Speed and frequency of a single spatial harmonic

For the circle the speed is constant. In any representation
of a moving ellipse the magnitude of the angular frequency
is determined by the path, since each velocity component
solves the harmonic oscillator equation.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {s ω : ℝ} {o u v : Space}

theorem ellipse_velocity (o u v : Space) (ω t : ℝ) (i : Fin 3) :
    deriv (ellipsePath o u v ω) t i.succ = ω * (-sin (ω*t)*u i + cos (ω*t)*v i) := by
  have h : Differentiable ℝ (ellipsePath o u v ω) :=
    differentiable_pi.mpr fun i r => (ellipse_analytic o u v ω i r (mem_univ _)).differentiableAt
  exact (hasDerivAt_pi.mp (h t).hasDerivAt i.succ).unique (ellipse_coordinate_deriv o u v ω t i)

theorem ellipse_speed (o : Space) (ω t : ℝ) (e : u ⬝ᵥ u = v ⬝ᵥ v) (f : u ⬝ᵥ v = 0) :
    pathSpeed (ellipsePath o u v ω) t = |ω| * radius3 u := by
  apply (sq_eq_sq₀ (show 0 ≤ pathSpeed _ _ from norm_nonneg _)
    (mul_nonneg (abs_nonneg _) (show 0 ≤ radius3 u from norm_nonneg _))).mp
  rw [pathSpeed,radius3_sq,mul_pow,sq_abs,radius3_sq]
  simp only [ellipse_velocity,dotProduct,Fin.sum_univ_three] at e f ⊢
  linear_combination ω^2*((u 0^2+u 1^2+u 2^2)*sin_sq_add_cos_sq (ω*t) -
    cos (ω*t)^2*e - 2*cos (ω*t)*sin (ω*t)*f)

private theorem ellipse_oscillator (o u v : Space) (ω t : ℝ) (i : Fin 3) :
    deriv (deriv (fun r => deriv (ellipsePath o u v ω) r i.succ)) t =
      -ω^2 * deriv (ellipsePath o u v ω) t i.succ := by
  have h (t : ℝ) : HasDerivAt (fun r => ω*r) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have a : (fun r => deriv (ellipsePath o u v ω) r i.succ) =
      fun r => ω * (-sin (ω*r)*u i + cos (ω*r)*v i) := funext fun r => ellipse_velocity o u v ω r i
  have b (r : ℝ) := ((((h r).sin.neg.mul_const (u i)).add
    ((h r).cos.mul_const (v i))).const_mul ω).deriv
  rw [a]
  erw [funext b]
  have k := (((((h t).cos.mul_const ω).neg.mul_const (u i)).add
    (((h t).sin.neg.mul_const ω).mul_const (v i))).const_mul ω).deriv
  erw [k]
  rw [ellipse_velocity]
  ring

theorem ellipse_frequency {o' u' v' : Space} {Ω : ℝ}
    (h : ellipsePath o u v ω = ellipsePath o' u' v' Ω)
    (moving : 0 < pathSpeed (ellipsePath o u v ω) t) : |ω| = |Ω| := by
  rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
  by_contra e
  apply moving.ne'
  apply (radius3_zero_iff _).mpr
  funext i
  have y := ellipse_oscillator o' u' v' Ω t i
  rw [← h,ellipse_oscillator] at y
  apply mul_left_cancel₀ (sub_ne_zero.mpr e)
  change _ = _ * (0:ℝ)
  linear_combination -y

/-!
## Classification of the harmonic tracks

A cluster of observations at a finite time determines the
whole path. A single harmonic can trace only a horizontal
circle or a meridian. A time reversal of the parametrization
is permitted and stationary paths are excluded by the equation.
-/

theorem round_ellipse_axes (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ (ellipsePath o u v ω)) :
    0 < |ω| ∧ 0 < radius3 u ∧ u ⬝ᵥ u = v ⬝ᵥ v ∧ u ⬝ᵥ v = 0 ∧ o ⬝ᵥ u = 0 ∧ o ⬝ᵥ v = 0 := by
  have p := nullTrack_moving hm.ne' eq hψ zero charge path 0
  have n : ω ≠ 0 := by
    rintro rfl
    rw [ellipse_zero_speed] at p
    exact p.false
  obtain ⟨a,b,c,d,k,t,_⟩ := round_track_mix hm.ne' eq hψ zero charge shell path
  have e : u ⬝ᵥ u = v ⬝ᵥ v ∧ u ⬝ᵥ v = 0 ∧ o ⬝ᵥ u = 0 ∧ o ⬝ᵥ v = 0 := by
    rcases lt_or_gt_of_ne n with w|w
    · have l : NullTrack (hopfMix m a b c d) (ellipsePath o u (-v) (-ω)) := by
        rwa [ellipsePath_neg,neg_neg]
      have y := neg_pos.mpr w
      obtain ⟨x,h⟩ := ellipse_axes hm y k l
      simpa using And.intro x (And.intro h (ellipse_offset hm y k l))
    obtain ⟨x,h⟩ := ellipse_axes hm w k t
    exact ⟨x,h,ellipse_offset hm w k t⟩
  rw [ellipse_speed o ω 0 e.1 e.2.1] at p
  exact ⟨abs_pos.mpr n,pos_of_mul_pos_right p (abs_nonneg _),e⟩

theorem round_ellipse_tracks (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (spots : ∃ᶠ r in 𝓝[≠] s, NullAt ψ (ellipsePath o u v ω r)) :
    let D := fun r => (∫ y, dipoleDensity ψ r y) / chargeAt ψ t
    NullTrack ψ (ellipsePath o u v ω) ∧
    ((|ω| = 2*m ∧ (∀ r, D r = 0) ∧ ∃ ρ h Ω φ : ℝ, 0 < ρ ∧ (ρ - √2)^2 + h^2 = 1 ∧
        (Ω = 2*m ∨ Ω = -(2*m)) ∧ ρ = radius3 u ∧ ellipsePath o u v ω = levelRing ρ h Ω φ) ∨
     (|ω| = m ∧ (∀ r, (D r)^2 + (D (r+π/(4*m)))^2 = 1/9) ∧ radius3 u = 1 ∧
       ∃ φ τ, ellipsePath o u v ω = meridian m φ τ)) := by
  intro D
  have path := round_analytic_track eq hψ zero charge shell (γ := ellipsePath o u v ω)
    (fun _ => rfl) (ellipse_analytic o u v ω) spots
  refine ⟨path,?_⟩
  obtain ⟨_,_,e,f,g,h⟩ := round_ellipse_axes hm eq hψ zero charge shell path
  have y (r : ℝ) : lossDen (ellipsePath o u v ω r) = 1 + o ⬝ᵥ o + u ⬝ᵥ u := by
    rw [ellipse_den o ω r e f,g,h,mul_zero,mul_zero,add_zero,add_zero]
  have z (r : ℝ) := ellipse_speed o ω r e f
  have p := nullTrack_moving hm.ne' eq hψ zero charge path 0
  rcases round_spherical_tracks hm eq hψ zero charge shell path y z with
    ⟨d,ρ,l,Ω,φ,x,q,w,r,j⟩|⟨d,_,r,φ,τ,j⟩
  · have b := ellipse_frequency (j.trans (ellipse_horizontal ρ l Ω φ)) p
    have a : |ω| = 2*m := by
      rw [b]
      rcases w with rfl|rfl <;> simp [abs_of_pos hm]
    rw [a] at r
    exact .inl ⟨a,d,ρ,l,Ω,φ,x,q,w,(mul_left_cancel₀ (by positivity : 2*m ≠ 0) r).symm,j⟩
  have b := ellipse_frequency (j.trans (ellipse_meridian m φ τ)) p
  rw [abs_of_pos hm] at b
  rw [b] at r
  exact .inr ⟨b,d,mul_left_cancel₀ hm.ne' (r.trans (mul_one m).symm),φ,τ,j⟩

end Zitter.SelfField
