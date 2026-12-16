/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.EllipseTracks

/-!
# Where the center can be

Prescribe the offset, the length of the cosine vector and
the absolute angular frequency. Necessity uses the full
ellipse result. Sufficiency uses a normalized explicit wave
for each of the two kinds of circle.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {s ω : ℝ} {o u v : Space}

private theorem half_lap (o u v : Space) (h : ω ≠ 0) (i : Fin 3) :
    ellipsePath o u v ω 0 i.succ + ellipsePath o u v ω (π/ω) i.succ = 2*o i := by
  simp [ellipsePath_apply,mul_div_cancel₀ _ h]
  ring

theorem ellipse_center {o' u' v' : Space} {Ω : ℝ}
    (h : ellipsePath o u v ω = ellipsePath o' u' v' Ω)
    (moving : 0 < pathSpeed (ellipsePath o u v ω) t) : o = o' := by
  have p : ω ≠ 0 := by
    rintro rfl
    rw [ellipse_zero_speed] at moving
    exact moving.false
  have k := ellipse_frequency h moving
  funext i
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← half_lap o u v p,h]
  rcases abs_eq_abs.mp k with rfl|rfl
  · exact half_lap o' u' v' p i
  rw [← neg_neg Ω,ellipsePath_neg]
  simp only [neg_neg]
  exact half_lap o' u' (-v') p i

theorem noncircle_spots_isolated (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (bad : u ⬝ᵥ u ≠ v ⬝ᵥ v ∨ u ⬝ᵥ v ≠ 0 ∨ radius3 u = 0) (ω s : ℝ) :
    ∀ᶠ r in 𝓝[≠] s, ¬NullAt ψ (ellipsePath o u v ω r) := by
  apply not_frequently.mp
  intro e
  have y := (round_ellipse_tracks hm eq hψ zero charge shell e).1
  obtain ⟨_,p,h,k,_,_⟩ := round_ellipse_axes hm eq hψ zero charge shell y
  exact bad.elim (· h) (fun v => v.elim (· k) p.ne')

theorem round_ellipse_spectrum
    (hm : 0 < m) (q g ρ Ω : ℝ) (o : Space) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ u v ω, NullTrack ψ (ellipsePath o u v ω) ∧ radius3 u = ρ ∧ |ω| = Ω) ↔
      q ≠ 0 ∧ |g| = 5 ∧
        ((Ω = 2*m ∧ 0 < ρ ∧ ∃ h : ℝ, o = ![0,0,h] ∧ (ρ-√2)^2+h^2 = 1) ∨
         (Ω = m ∧ ρ = 1 ∧ o = 0)) := by
  constructor
  · rintro ⟨ψ,w,e,z,c,u,v,ω,p,rfl,rfl⟩
    have d := (c 0).1.trans_ne one_ne_zero
    have a := round_zero_shell (c 0).2
    obtain ⟨b,f⟩ := round_track_strength hm.ne' e w z d a p
    have l := nullTrack_moving hm.ne' e w z d p 0
    have k := (round_ellipse_tracks hm e w z d a (s := 0)
      (Eventually.of_forall fun r => (p.2 r).2).frequently).2
    refine ⟨b,f,?_⟩
    rcases k with ⟨j,_,ρ,h,Ω,φ,q,y,_,rfl,g⟩|⟨j,_,n,φ,τ,g⟩
    · exact .inl ⟨j,q,h,
        ellipse_center (g.trans (ellipse_horizontal (radius3 u) h Ω φ)) l,y⟩
    exact .inr ⟨j,n,ellipse_center (g.trans (ellipse_meridian m φ τ)) l⟩
  rintro ⟨hq,hg,⟨rfl,y,h,rfl,r⟩|⟨am,rfl,rfl⟩⟩
  · obtain ⟨φ,p,_⟩ := horizontal_track_at hm y r
    obtain ⟨ψ,w,e,z,c,b⟩ := rotated_track_exists hq hg p
    rw [ellipse_horizontal] at b
    refine ⟨ψ,w,e,z,c,_,_,_,b,?_,abs_of_pos (by positivity)⟩
    apply (sq_eq_sq₀ (show 0 ≤ radius3 _ from norm_nonneg _) y.le).mp
    rw [radius3_sq,Fin.sum_univ_three]
    change (ρ*cos φ)^2 + (ρ*sin φ)^2 + (0:ℝ)^2 = _
    linear_combination ρ^2*sin_sq_add_cos_sq φ
  subst Ω
  obtain ⟨ψ,w,e,z,c,b⟩ := rotated_track_exists hq hg (meridian_nullTrack m)
  rw [ellipse_meridian] at b
  refine ⟨ψ,w,e,z,c,_,_,_,b,?_,abs_of_pos hm⟩
  apply (sq_eq_sq₀ (show 0 ≤ radius3 _ from norm_nonneg _) zero_le_one).mp
  rw [radius3_sq,Fin.sum_univ_three]
  simp


theorem round_orbit_center (hm : 0 < m) (q g : ℝ) (o : Space) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ u v ω, NullTrack ψ (ellipsePath o u v ω) ∧ radius3 u = 1/(2*m) ∧
        ∀ s, pathSpeed (ellipsePath o u v ω) s = 1) ↔
      q ≠ 0 ∧ |g| = 5 ∧ ∃ h : ℝ, o = ![0,0,h] ∧ (1/(2*m)-√2)^2+h^2 = 1 := by
  have i := round_ellipse_spectrum hm q g (1/(2*m)) (2*m) o
  have a : 0 < 2*m := by positivity
  have p : 0 < 1/(2*m) := by positivity
  rw [or_iff_left (fun h => (show 2*m ≠ m by linarith) h.1),
    and_iff_right rfl,and_iff_right p] at i
  rw [← i]
  constructor
  · rintro ⟨ψ,w,e,z,c,u,v,ω,k,r,s⟩
    obtain ⟨_,_,f,h,_⟩ := round_ellipse_axes hm e w z ((c 0).1.trans_ne one_ne_zero)
      (round_zero_shell (c 0).2) k
    have l := s 0
    rw [ellipse_speed o ω 0 f h,r,← mul_div_assoc,mul_one,div_eq_iff a.ne',one_mul] at l
    exact ⟨ψ,w,e,z,c,u,v,ω,k,r,l⟩
  rintro ⟨ψ,w,e,z,c,u,v,ω,k,r,s⟩
  obtain ⟨_,_,f,h,_⟩ := round_ellipse_axes hm e w z ((c 0).1.trans_ne one_ne_zero)
    (round_zero_shell (c 0).2) k
  exact ⟨ψ,w,e,z,c,u,v,ω,k,r,fun t => by rw [ellipse_speed o ω t f h,s,r,mul_div_cancel₀ _ a.ne']⟩

theorem round_orbit_radius (hm : 0 < m) (q g : ℝ) :
    (∃ o : Space,
      (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
        (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
        (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
        ∃ u v ω, NullTrack ψ (ellipsePath o u v ω) ∧ radius3 u = 1/(2*m) ∧
          ∀ s, pathSpeed (ellipsePath o u v ω) s = 1)) ↔
      q ≠ 0 ∧ |g| = 5 ∧ (√2-1)/2 ≤ m ∧ m ≤ (√2+1)/2 := by
  simp only [round_orbit_center hm]
  have p : 0 < 2*m := by positivity
  rw [div_le_iff₀ zero_lt_two,le_div_iff₀ zero_lt_two,mul_comm m 2,
    ← torus_reciprocal p,← torus_heights]
  constructor
  · rintro ⟨o,b,k,h,_,e⟩
    exact ⟨b,k,h,e⟩
  rintro ⟨b,k,h,e⟩
  exact ⟨_,b,k,h,rfl,e⟩

end Zitter.SelfField
