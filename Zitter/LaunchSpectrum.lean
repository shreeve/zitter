/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LaunchBound

/-!
# Sharp thresholds at one instant and on a time window

A balanced mixture gives a flash at the origin. It realizes
the smallest possible instantaneous speed, and the analytic
lift gives continuity of that speed. The results below work
at either sign of the prescribed field and any length scale.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {r : ℝ}

theorem balanced_origin (m : ℝ) : NullAt (rotatedPair m (π / 4)) 0 := by
  rw [rotatedPair,unitary_null_iff (unitary_rotation (π/4))]
  left
  simp [hopfLinear,hopf_coordinate_examples.1,hopf_coordinate_examples.2.1,
    massTurn,cos_pi_div_four,sin_pi_div_four]

theorem scaled_origin_example (hr : 0 < r) (hm : 0 < m) (hq : q ≠ 0) (hg : |g| = 5) :
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
      DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ ∧
      (∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      NullAt ψ 0 := by
  obtain ⟨γ,p,j,_⟩ := unitary_periodic_lift (div_pos hm hr).ne' (unitary_rotation (π/4))
    (balanced_origin (m/r)) 0
  obtain ⟨φ,u,e,z,c,k⟩ := rotated_track_exists hq hg p.track
  obtain ⟨ψ,y,d,a,b,δ,n,v,_⟩ := dilate_round_track hr e u z c k
  rw [mul_div_cancel₀ _ hr.ne'] at d
  have w := (n.2 0).2
  change γ 0 = 0 at j
  rw [v,mul_zero,j,smul_zero] at w
  exact ⟨ψ,y,d,a,b,w⟩

theorem scaled_launch_spectrum (hr : 0 < r) (hm : 0 < m) (q g V : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
      DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ ∧
      (∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, RepeatingTrack m ψ γ ∧ γ 0 = 0 ∧ pathSpeed γ 0 = V) ↔
    q ≠ 0 ∧ |g| = 5 ∧ m ≤ 2 * r * V := by
  constructor
  · rintro ⟨ψ,h,e,z,c,γ,p,j,v⟩
    obtain ⟨_,l⟩ := scaled_shell_zero hr (c 0).2
    obtain ⟨b,d,u⟩ := scaled_launch_bound hr hm e h z ((c 0).1.trans_ne one_ne_zero) l
      (p.track.1 0) (Eventually.of_forall p.track.2).frequently
    rw [v,j,smul_zero] at u
    exact ⟨b,d,by simpa [lossDen] using u⟩
  rintro ⟨hq,hg,b⟩
  obtain ⟨ψ,h,e,z,c,w⟩ := scaled_origin_example hr hm hq hg
  obtain ⟨_,l⟩ := scaled_shell_zero hr (c 0).2
  refine ⟨ψ,h,e,z,c,(scaled_flash_speeds (x := 0) hr hm.ne' e h z
    ((c 0).1.trans_ne one_ne_zero) l).mpr ?_⟩
  have v := pos_of_mul_pos_right (hm.trans_le b) (by positivity : 0 ≤ 2*r)
  refine ⟨v.le,hg,w,?_⟩
  rw [scaled_hopf_size hq hg,smul_zero]
  norm_num [lossDen]
  nlinarith only [sq_le_sq₀ hm.le (by positivity : 0 ≤ 2*r*V) |>.mpr b]

theorem RepeatingTrack.continuous_speed (p : RepeatingTrack m ψ γ) : Continuous (pathSpeed γ) := by
  have d := (p.analytic.contDiff (n := 1)).continuous_deriv le_rfl
  have u : Continuous (fun t => (fun i : Fin 3 => deriv γ t i.succ)) :=
    continuous_pi fun i => (continuous_apply i.succ).comp d
  unfold pathSpeed radius3
  exact Continuous.norm (Continuous.comp (ContinuousLinearEquiv.continuous _) u)

theorem scaled_window_spectrum (hr : 0 < r) (hm : 0 < m) (q g V : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
      DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ ∧
      (∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, RepeatingTrack m ψ γ ∧ γ 0 = 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), pathSpeed γ s ≤ V) ↔
    q ≠ 0 ∧ |g| = 5 ∧ m < 2 * r * V := by
  constructor
  · rintro ⟨ψ,h,e,z,c,γ,p,_,v⟩
    obtain ⟨_,l⟩ := scaled_shell_zero hr (c 0).2
    have a := (c 0).1.trans_ne one_ne_zero
    obtain ⟨b,d,_⟩ := scaled_launch_bound hr hm e h z a l
      (p.track.1 0) (Eventually.of_forall p.track.2).frequently
    exact ⟨b,d,scaled_window_bound hr hm e h z a l p.track
      (s := 0) (eventually_nhdsWithin_of_eventually_nhds v).frequently⟩
  rintro ⟨hq,hg,b⟩
  obtain ⟨ψ,h,e,z,c,γ,p,j,v⟩ := (scaled_launch_spectrum hr hm q g (m/(2*r))).mpr
    ⟨hq,hg,(mul_div_cancel₀ _ (by positivity : 2*r ≠ 0)).symm.le⟩
  have lt : pathSpeed γ 0 < V := by
    rw [v,div_lt_iff₀ (by positivity),mul_comm V]
    exact b
  exact ⟨ψ,h,e,z,c,γ,p,j,((p.continuous_speed.continuousAt).eventually_lt
    (continuousAt_const (y := V)) lt).mono fun _ k => k.le⟩

/-- Allow any shape or starting point. A single speed cap over
all time has a lower mass threshold than a short window. -/
theorem scaled_all_time_spectrum (hr : 0 < r) (hm : 0 < m) (q g V : ℝ) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
      DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ ∧
      (∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0) ∧
      (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
      ∃ γ, NullTrack ψ γ ∧ ∀ s, pathSpeed γ s ≤ V) ↔
    q ≠ 0 ∧ |g| = 5 ∧ 2 * m ≤ (1 + √2) * V * r := by
  constructor
  · rintro ⟨ψ,h,e,z,c,γ,p,v⟩
    obtain ⟨_,l⟩ := scaled_shell_zero hr (c 0).2
    exact scaled_track_bound hr hm e h z ((c 0).1.trans_ne one_ne_zero) l p v
  rintro ⟨hq,hg,b⟩
  have y : 2 * (m / r) ≤ (1 + √2) * V := by rwa [← mul_div_assoc,div_le_iff₀ hr]
  obtain ⟨ψ,h,e,z,c,γ,p,v⟩ :=
    (round_track_spectrum (div_pos hm hr) q g V).mpr ⟨hq,hg,y⟩
  obtain ⟨φ,u,d,a,w,δ,n,_,j⟩ := dilate_round_track hr e h z c p
  rw [mul_div_cancel₀ _ hr.ne'] at d
  exact ⟨φ,u,d,a,w,δ,n,fun s => ((j s).trans (v _)).le⟩

/-- Equality of the energy bound for one light-speed reading.
A complete cap at the same speed fails immediately. -/
theorem launch_energy_attained (hm : 0 < m) (hq : q ≠ 0) (hg : |g| = 5) :
    ∃ r : ℝ, 0 < r ∧
      (∀ s, let E := ∫ y, radiationStress (dilatePotential r (hopfPotential q g)) 0 0 (slice s y)
        2 * (q ^ 2 * E) = 25 * π ^ 2 * m) ∧
      (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
        DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ ∧
        (∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0) ∧
        (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
        ∃ γ, RepeatingTrack m ψ γ ∧ γ 0 = 0 ∧ pathSpeed γ 0 = 1 ∧
          ∀ᶠ s in 𝓝[≠] (0 : ℝ), 1 < pathSpeed γ s) := by
  have p : 0 < m/2 := by positivity
  obtain ⟨ψ,h,e,z,c,γ,k,j,v⟩ := (scaled_launch_spectrum p hm q g 1).mpr ⟨hq,hg,by linarith⟩
  refine ⟨m/2,p,fun s => ?_,ψ,h,e,z,c,γ,k,j,v,?_⟩
  · intro E
    have a : q^2*E = _ := scaled_five_energy hq hg p s
    rw [a]
    ring
  by_contra bad
  have n := not_eventually.mp bad
  obtain ⟨_,l⟩ := scaled_shell_zero p (c 0).2
  have a := scaled_window_bound p hm e h z ((c 0).1.trans_ne one_ne_zero) l k.track
    (V := 1) (s := 0) (n.mono fun _ b => not_lt.mp b)
  linarith

theorem flashVelocities_examples :
    let ψ := rotatedPair 2 (π / 4)
    (flashVelocities ψ 0 (1/2)).encard = 0 ∧
      (flashVelocities ψ 0 1).encard = 1 ∧ (flashVelocities ψ 0 2).encard = 2 := by
  intro ψ
  have h : RadialDensity ψ 0 := by
    intro x w u v b
    unfold ψ
    rw [rotatedPair_density,rotatedPair_density]
    exact radial_lossClock _ _ x w u v b
  have e := rotatedPair_dirac one_ne_zero 2 (π/4)
  have z := rotatedPair_zero one_ne_zero 2 (π/4)
  rw [← dilatePotential_one (hopfPotential 1 5)] at e z
  obtain ⟨_,l⟩ := scaled_shell_zero one_pos h
  have a (v : ℝ) (hv : 0 ≤ v) := scaled_flash_choices one_pos (by norm_num : (2:ℝ) ≠ 0)
    e (rotatedPair_smooth _ _) z ((rotatedPair_charge _ _ 0).trans_ne one_ne_zero) l
    (by norm_num) (balanced_origin 2) hv
  unfold ψ
  rw [a _ (by norm_num),a _ (by norm_num),a _ (by norm_num),
    scaled_hopf_size one_ne_zero (by norm_num : |(5:ℝ)| = 5)]
  norm_num [lossDen]

theorem repeatingTrack_examples (m : ℝ) (hm : 0 < m) :
    (∃ γ, RepeatingTrack m (rotatedPair m (π/4)) γ ∧ γ 0 = 0) ∧
    NullTrack (rotatedPair m (π/4)) (meridian m 0 0) ∧
    ¬RepeatingTrack m (rotatedPair m (π/4)) (meridian m 0 0) := by
  obtain ⟨γ,p,j,_⟩ := unitary_periodic_lift hm.ne' (unitary_rotation (π/4)) (balanced_origin m) m
  refine ⟨⟨γ,p,j⟩,meridian_nullTrack m,fun h => ?_⟩
  have k : meridian m 0 0 (0 + π/m) 1 = meridian m 0 0 0 1 := h.period 0 0
  norm_num [meridian,mul_div_cancel₀ _ hm.ne'] at k

end Zitter.SelfField
