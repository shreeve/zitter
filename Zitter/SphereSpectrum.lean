/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SphericalTracks

/-!
# Constructing the two branches

Both field orientations admit the appropriate normalized wave.
For the horizontal family take an unmixed pair and for the
vertical great circle take a balanced pair.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {ρ h ω φ : ℝ}

theorem horizontal_track_at (hm : 0 < m) (p : 0 < ρ) (torus : (ρ - √2) ^ 2 + h ^ 2 = 1) :
    ∃ φ : ℝ, NullTrack (rotatedPair m 0) (levelRing ρ h (2*m) φ) ∧
      (∀ s, pathSpeed (levelRing ρ h (2*m) φ) s = 2*m*ρ) ∧
      (∀ s, lossDen (levelRing ρ h (2*m) φ s) = 2*√2*ρ) := by
  obtain ⟨φ,k⟩ := (rotated_zero_torus p m h).mpr torus
  obtain ⟨e,w⟩ := levelRing_speed p h φ (show 0 < 2*m by positivity)
  refine ⟨φ,⟨e,fun s => ⟨rfl,k s⟩⟩,fun s => (w s).trans (mul_comm _ _),fun s => ?_⟩
  rw [levelRing_den]
  linear_combination torus - sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem levelRing_antipodal (hω : ω ≠ 0) (ρ φ : ℝ) :
    ∃ s t, ∀ i : Fin 3, levelRing ρ 0 ω φ t i.succ = -levelRing ρ 0 ω φ s i.succ := by
  refine ⟨0,π/ω,fun i => ?_⟩
  fin_cases i <;> simp [levelRing,mul_div_cancel₀ _ hω,add_comm π]

theorem meridian_antipodal (hm : m ≠ 0) (φ : ℝ) :
    ∃ s t, ∀ i : Fin 3, meridian m φ 0 t i.succ = -meridian m φ 0 s i.succ := by
  refine ⟨0,π/m,fun i => ?_⟩
  fin_cases i <;> simp [meridian,mul_div_cancel₀ _ hm]

/-!
## Sharp spectra on a prescribed sphere and through opposite points

The parameter R is one plus squared distance to the origin.
On R = 2 there is a second speed, realized by a meridian.
Demanding a pair of antipodal spatial points instead restricts
the horizontal branch to its two equators.
-/

theorem torus_sphere_iff (R V m : ℝ) :
    (∃ ρ h : ℝ, 0 < ρ ∧ (ρ-√2)^2+h^2 = 1 ∧ R = 2*√2*ρ ∧ V = 2*m*ρ) ↔
      4-2*√2 ≤ R ∧ R ≤ 4+2*√2 ∧ √2*V = m*R := by
  have a := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have p : 0 < 2*√2 := by positivity
  constructor
  · rintro ⟨ρ,h,_,e,rfl,rfl⟩
    obtain ⟨l,u⟩ := (torus_heights ρ).mp ⟨h,e⟩
    exact ⟨by linarith [mul_le_mul_of_nonneg_left l p.le],
      by linarith [mul_le_mul_of_nonneg_left u p.le],by ring⟩
  rintro ⟨l,u,e⟩
  let ρ := R/(2*√2)
  have w : R = 2*√2*ρ := (mul_div_cancel₀ _ p.ne').symm
  have h : √2-1 ≤ ρ ∧ ρ ≤ √2+1 := by
    unfold ρ
    rw [le_div_iff₀ p,div_le_iff₀ p]
    constructor <;> linarith
  obtain ⟨z,k⟩ := (torus_heights ρ).mpr h
  refine ⟨ρ,z,ring_endpoints.1.trans_le h.1,k,w,?_⟩
  apply mul_left_cancel₀ (by positivity : √2 ≠ 0)
  linear_combination e + m*w

theorem round_sphere_spectrum (hm : 0 < m) (q g R V : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, NullTrack ψ γ ∧ (∀ s, lossDen (γ s) = R) ∧ ∀ s, pathSpeed γ s = V) ↔
      q ≠ 0 ∧ |g| = 5 ∧
      ((4-2*√2 ≤ R ∧ R ≤ 4+2*√2 ∧ √2*V = m*R) ∨ (R = 2 ∧ V = m)) := by
  rw [← torus_sphere_iff]
  constructor
  · rintro ⟨ψ,w,u,z,c,γ,p,h,v⟩
    have d := (c 0).1.trans_ne one_ne_zero
    have e := round_zero_shell (c 0).2
    have y := round_track_strength hm.ne' u w z d e p
    refine ⟨y.1,y.2,?_⟩
    rcases round_spherical_tracks hm u w z d e p h v with
      ⟨_,ρ,f,ω,φ,r,k,_,b,rfl⟩|⟨_,a,b,_⟩
    · left
      refine ⟨ρ,f,r,k,?_,b⟩
      rw [← h 0,levelRing_den]
      linear_combination k - sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    exact .inr ⟨a,b⟩
  rintro ⟨hq,hg,⟨ρ,h,p,y,rfl,rfl⟩|⟨rfl,hv⟩⟩
  · obtain ⟨φ,r,v,k⟩ := horizontal_track_at hm p y
    obtain ⟨ψ,w,u,z,c,d⟩ := rotated_track_exists hq hg r
    exact ⟨ψ,w,u,z,c,_,d,k,v⟩
  subst V
  obtain ⟨ψ,w,u,z,c,d⟩ := rotated_track_exists hq hg (meridian_nullTrack m)
  exact ⟨ψ,w,u,z,c,_,d,meridian_den m 0 0,fun s => (meridian_speed m 0 0 s).trans
    (abs_of_pos hm)⟩

theorem unit_sphere_light (hm : 0 < m) (q g : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, NullTrack ψ γ ∧ (∀ s, lossDen (γ s) = 2) ∧ ∀ s, pathSpeed γ s = 1) ↔
      q ≠ 0 ∧ |g| = 5 ∧ (m = √2/2 ∨ m = 1) := by
  have a := ring_endpoints.1
  rw [round_sphere_spectrum hm]
  simp only [show 4-2*√2 ≤ 2 by linarith,show 2 ≤ 4+2*√2 by linarith,
    true_and,mul_one,eq_comm (a := 1) (b := m),show √2 = m*2 ↔ m = √2/2 by
      constructor <;> intro k <;> linarith]

/-!
## Reaching opposite points, and imposing the zitter radius

The opposite-point requirement permits two horizontal equators
and a meridian. Independently, a path at light speed constrained
to the radius 1/(2m) has only the two equatorial solutions.
These are geometric constraints on flashes, with the field length
held fixed.
-/

theorem equator_mass_iff (m : ℝ) :
    (∃ ρ : ℝ, 0 < ρ ∧ (ρ-√2)^2+(0:ℝ)^2 = 1 ∧ 1 = 2*m*ρ) ↔
      m = (√2-1)/2 ∨ m = (√2+1)/2 := by
  have k := ring_endpoints.2
  constructor
  · rintro ⟨ρ,p,h,v⟩
    rcases (torus_equator ρ).mp h with y|y
    · right
      apply mul_left_cancel₀ p.ne'
      rw [y] at v ⊢
      linear_combination -v/2-k/2
    left
    apply mul_left_cancel₀ p.ne'
    rw [y] at v ⊢
    linear_combination -v/2-k/2
  rintro (e|e)
  · refine ⟨√2+1,by positivity,(torus_equator _).mpr (.inr rfl),?_⟩
    rw [e]
    linear_combination -k
  refine ⟨√2-1,ring_endpoints.1,(torus_equator _).mpr (.inl rfl),?_⟩
  rw [e]
  linear_combination -k

theorem round_antipodal_light (hm : 0 < m) (q g : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, NullTrack ψ γ ∧ (∃ R, ∀ s, lossDen (γ s) = R) ∧
        (∀ s, pathSpeed γ s = 1) ∧ ∃ s t, ∀ i : Fin 3, γ t i.succ = -γ s i.succ) ↔
      q ≠ 0 ∧ |g| = 5 ∧ (m = 1 ∨ m = (√2-1)/2 ∨ m = (√2+1)/2) := by
  rw [← equator_mass_iff]
  constructor
  · rintro ⟨ψ,w,u,z,c,γ,p,⟨R,h⟩,v,⟨r,s,op⟩⟩
    have d := (c 0).1.trans_ne one_ne_zero
    have e := round_zero_shell (c 0).2
    have y := round_track_strength hm.ne' u w z d e p
    refine ⟨y.1,y.2,?_⟩
    rcases round_spherical_tracks hm u w z d e p h v with
      ⟨_,ρ,f,ω,φ,a,k,_,b,rfl⟩|⟨_,_,b,_⟩
    · have h : f = -f := op 2
      rw [show f = 0 by linarith] at k
      exact .inr ⟨ρ,a,k,b⟩
    exact .inl b.symm
  rintro ⟨hq,hg,h|⟨ρ,l,k,e⟩⟩
  · obtain ⟨ψ,w,u,z,c,d⟩ := rotated_track_exists hq hg (meridian_nullTrack m)
    exact ⟨ψ,w,u,z,c,_,d,⟨2,meridian_den m 0 0⟩,
      fun s => by rw [meridian_speed,abs_of_pos hm,h],meridian_antipodal hm.ne' _⟩
  obtain ⟨φ,r,v,y⟩ := horizontal_track_at hm l k
  obtain ⟨ψ,w,u,z,c,d⟩ := rotated_track_exists hq hg r
  exact ⟨ψ,w,u,z,c,_,d,⟨_,y⟩,fun s => (v s).trans e.symm,
    levelRing_antipodal (by positivity) _ _⟩

theorem round_zitter_radius (hm : 0 < m) (q g : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
      (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, NullTrack ψ γ ∧ (∀ s, lossDen (γ s) = 1+(1/(2*m))^2) ∧ ∀ s, pathSpeed γ s = 1) ↔
      q ≠ 0 ∧ |g| = 5 ∧ (m = (√2-1)/2 ∨ m = (√2+1)/2) := by
  rw [round_sphere_spectrum hm,← torus_sphere_iff,← equator_mass_iff]
  have p : 0 < 2*m := by positivity
  simp only [and_congr_right_iff]
  intro _ _
  constructor
  · rintro (⟨ρ,h,r,y,b,e⟩|⟨a,b⟩)
    · have g : 1/(2*m) = ρ := by rw [div_eq_iff p.ne',mul_comm]; exact e
      rw [g] at b
      have z : h = 0 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [z] at y
      exact ⟨ρ,r,y,e⟩
    rw [← b] at a
    norm_num at a
  rintro ⟨ρ,r,y,e⟩
  have g : 1/(2*m) = ρ := by rw [div_eq_iff p.ne',mul_comm]; exact e
  left
  refine ⟨ρ,0,r,y,?_,e⟩
  rw [g]
  linear_combination y - sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

end Zitter.SelfField
