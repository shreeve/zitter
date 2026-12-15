/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TrackBound

/-!
# Which masses allow a constant-speed flash?

One unmixed wave per field orientation suffices for every
allowed speed, including the limiting value. Horizontal
circles on their own miss the high speeds at low mass.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q m g t ρ ω : ℝ} {γ : ℝ → Spacetime}

theorem rotated_track_exists (hq : q ≠ 0) (hg : |g| = 5) {θ : ℝ}
    (path : NullTrack (rotatedPair m θ) γ) :
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧ NullTrack ψ γ := by
  have h := rotatedPair_smooth m θ
  have b (t) : chargeAt (rotatedPair m θ) t = 1 ∧ RadialDensity (rotatedPair m θ) t := by
    refine ⟨rotatedPair_charge m θ t,fun x w hx hw y => ?_⟩
    rw [rotatedPair_density,rotatedPair_density]
    exact radial_lossClock m t x w hx hw y
  rcases le_total 0 g with z|z
  · rw [abs_of_nonneg z] at hg
    rw [hg]
    exact ⟨_,h,rotatedPair_dirac hq m θ,rotatedPair_zero hq m θ,b,path⟩
  rw [abs_of_nonpos z] at hg
  have n := neg_ne_zero.mpr hq
  obtain ⟨f,w⟩ := hopf_flip_full (rotatedPair_dirac n m θ) h (rotatedPair_zero n m θ)
  rw [neg_neg,← hg,neg_neg] at f w
  exact ⟨_,flip_smooth h,f,w,fun t => ⟨(flip_charge _ t).trans (b t).1,flip_radial (b t).2⟩,
    nullTrack_flip.mpr path⟩

theorem round_zero_shell (h : RadialDensity ψ 0) :
    ∀ w : Spacetime, w 0 = 0 → lossDen w = 2 →
      waveCurrent (ψ w) 0 = waveCurrent (ψ (basis 1)) 0 :=
  fun w t p => h w (basis 1) t (by simp [basis]) (by rw [p];norm_num [lossDen,basis])

theorem round_track_spectrum (hm : 0 < m) (q g V : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, NullTrack ψ γ ∧ ∀ s, pathSpeed γ s = V) ↔
      q ≠ 0 ∧ |g| = 5 ∧ 2*m ≤ (1+√2)*V := by
  constructor
  · rintro ⟨ψ,hψ,eq,zero,r,γ,k,v⟩
    have y := round_zero_shell (r 0).2
    obtain ⟨a,b,e,_⟩ := round_track_bound hm eq hψ zero
      ((r 0).1.trans_ne one_ne_zero) y k (fun s => (v s).le)
    exact ⟨a,b,e⟩
  rintro ⟨hq,hg,e⟩
  obtain ⟨γ,path,v⟩ := rotated_zero_all_speeds hm ((track_cap_iff m V).mp e)
  obtain ⟨ψ,w,u,z,c,d⟩ := rotated_track_exists hq hg path
  exact ⟨ψ,w,u,z,c,γ,d,v⟩

theorem round_track_light (hm : 0 < m) (q g : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, NullTrack ψ γ ∧ ∀ s, pathSpeed γ s = 1) ↔
      q ≠ 0 ∧ |g| = 5 ∧ m ≤ (1+√2)/2 := by
  rw [round_track_spectrum hm,mul_one,le_div_iff₀ zero_lt_two,mul_comm m 2]

/-!
## Removing the density constraint

Every nonconstant multiplet supports every positive label speed
at every positive mass. Even then an instantaneous stop at a
flash on such a track is impossible.
-/

theorem nullTrack_moving (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (path : NullTrack ψ γ) (s : ℝ) : 0 < pathSpeed γ s := by
  apply lt_of_le_of_ne (show 0 ≤ pathSpeed γ s from norm_nonneg _)
  intro h
  have w := (radius3_zero_iff _).mp h.symm
  have d := (path.1 s).hasDerivAt
  have y : deriv γ s = basis 0 + (0:ℝ) • hopfUnit (γ s) := by
    rw [zero_smul,add_zero]
    funext i
    cases i using Fin.cases with
    | zero =>
      have k := hasDerivAt_pi.mp d 0
      have t (u) := (path.2 u).1
      simp only [t] at k
      simpa [basis] using k.unique (hasDerivAt_id' s)
    | succ i =>
      have k := congrFun w i
      simpa [basis] using k
  rw [y] at d
  obtain ⟨r,k⟩ := (hopf_aligned_isolated hm eq hψ zero charge (path.2 s).2.1 d).exists
  exact k (path.2 r).2

theorem levelRing_signed_speed (ρ h ω φ : ℝ) :
    Differentiable ℝ (levelRing ρ h ω φ) ∧
    ∀ s, pathSpeed (levelRing ρ h ω φ) s = |ρ*ω| := by
  have d (t) : HasDerivAt (levelRing ρ h ω φ)
      ![1, -ρ*ω*sin (ω*t+φ),ρ*ω*cos (ω*t+φ),0] t := by
    have e := ((hasDerivAt_id' t).const_mul ω).add_const φ
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_id' t
    · convert e.cos.const_mul ρ using 1
      · rfl
      ring_nf
      rfl
    · convert e.sin.const_mul ρ using 1
      · rfl
      ring_nf
      rfl
    exact hasDerivAt_const t h
  refine ⟨fun t => (d t).differentiableAt,fun t => ?_⟩
  apply (sq_eq_sq₀ (show 0 ≤ pathSpeed (levelRing ρ h ω φ) t from norm_nonneg _)
    (abs_nonneg _)).mp
  rw [sq_abs,pathSpeed,(d t).deriv,radius3_sq,Fin.sum_univ_three]
  simp only [Fin.reduceSucc,Matrix.cons_val]
  linear_combination (ρ*ω)^2 * sin_sq_add_cos_sq (ω*t+φ)

theorem levelRing_speed (hr : 0 < ρ) (h φ : ℝ) (p : 0 < ω) :
    Differentiable ℝ (levelRing ρ h ω φ) ∧
    ∀ s, pathSpeed (levelRing ρ h ω φ) s = ρ*ω := by
  simpa only [abs_of_pos (mul_pos hr p)] using levelRing_signed_speed ρ h ω φ

theorem hopf_track_spectrum (hm : 0 < m) (q g V : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1) ∧
      ∃ γ, NullTrack ψ γ ∧ ∀ s, pathSpeed γ s = V) ↔
      q ≠ 0 ∧ 0 < V ∧ ∃ k : ℕ, 0 < k ∧ |g| = 3 + 2*k := by
  constructor
  · rintro ⟨ψ,hψ,eq,zero,c,γ,path,h⟩
    have p := (c 0).trans_ne one_ne_zero
    obtain ⟨a,k,e⟩ := hopf_amplitude hψ (fun _ => zero _) p
    have v := nullTrack_moving hm.ne' eq hψ zero p path 0
    rw [h] at v
    refine ⟨a,v,k,Nat.pos_of_ne_zero (fun y => ?_),e⟩
    exact track_not_three hm.ne' eq hψ zero p path (by simpa [y] using e)
  rintro ⟨a,v,k,y,e⟩
  have p : 0 < 2*m := by positivity
  have r := div_pos v p
  obtain ⟨ψ,w,u,z,c,_,f⟩ := (level_ring_spectrum hm r q g 1 (2*m) 0).mpr
    ⟨p,a,by simp,k,1,e,by decide,y,by simp⟩
  obtain ⟨d,b⟩ := levelRing_speed r 1 0 p
  exact ⟨ψ,w,u,z,c,_,⟨d,fun t => ⟨rfl,f t⟩⟩,fun s => (b s).trans (div_mul_cancel₀ _ p.ne')⟩

end Zitter.SelfField
