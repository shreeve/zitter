/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MagneticSpectrum

/-!
# Cost of a bounded-speed label of lightlike current

The classical energy is that of the prescribed magnetic
field throughout space. The causal speed cap concerns a
moving label and is a hypothesis. The minimum is attained at
the smaller equator. No self-field interpretation is assumed.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {s r : ℝ}

theorem scaled_five_energy (hq : q ≠ 0) (hg : |g| = 5) (hr : 0 < r) (s : ℝ) :
    let E := ∫ y, radiationStress (dilatePotential r (hopfPotential q g)) 0 0 (slice s y)
    q^2*E = 25*r*π^2 := by
  have e := (hopf_scaled_integrals hq hr g s).1
  dsimp only
  rw [e,← sq_abs g,hg]
  field_simp
  ring

theorem track_energy_speed (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) (s : ℝ) :
    let E := ∫ y, radiationStress (dilatePotential r (hopfPotential q g)) 0 0 (slice s y)
    50*π^2*(√2-1)*m ≤ q^2*E*V := by
  intro E
  obtain ⟨hq,hg,b⟩ := scaled_track_bound hr hm eq hψ zero charge shell path cap
  rw [mul_assoc] at b
  have w := (track_cap_iff m (V*r)).mp b
  have e : q^2*E = _ := scaled_five_energy hq hg hr s
  rw [e]
  linear_combination 25*π^2*w

theorem track_energy_cost
    (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen (r • w) = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ)
    (cap : ∀ s, pathSpeed γ s ≤ 1)
    (ha : q ^ 2 / (4 * π) ≤ 1 / 137) (s : ℝ) :
    let E := ∫ y, radiationStress (dilatePotential r (hopfPotential q g)) 0 0 (slice s y)
    2228 * m < E := by
  intro E
  obtain ⟨hq,_,_⟩ := scaled_track_bound hr hm eq hψ zero charge shell path cap
  have k : 50*π^2*(√2-1)*m ≤ q^2*E*1 :=
    track_energy_speed hr hm eq hψ zero charge shell path cap s
  have y : (1.4142:ℝ) < √2 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  have d : 2228*q^2 < 50*π^2*(√2-1) := by
    have b := (div_le_iff₀ (by positivity : 0 < 4*π)).mp ha
    have f := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left y pi_pos) pi_pos
    have g := mul_lt_mul_of_pos_left pi_gt_d4 pi_pos
    linarith only [b,f,g,pi_pos]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg q)
  linarith only [k,mul_lt_mul_of_pos_right d hm]

theorem track_energy_attained (hm : 0 < m) (hq : q ≠ 0) (hg : |g| = 5) :
    ∃ r : ℝ, 0 < r ∧
      (∀ s, let E := ∫ y, radiationStress (dilatePotential r (hopfPotential q g)) 0 0 (slice s y)
        q^2*E = 50*π^2*(√2-1)*m) ∧
      (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧
        DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ ∧
        (∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0) ∧
        (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
        ∃ γ, NullTrack ψ γ ∧ ∀ s, pathSpeed γ s = 1) := by
  let r := 2*m*(√2-1)
  have h := ring_endpoints.1
  have p : 0 < r := by unfold r; positivity
  have a : m/r = (√2+1)/2 := by
    rw [div_eq_iff p.ne']
    unfold r
    linear_combination -m*ring_endpoints.2
  obtain ⟨ψ,w,e,z,c,γ,y,b,_⟩ := (scaled_light_field_spectrum p hm q g (10*m^2)).mpr
    ⟨hq,hg,.inl ⟨by rw [a]; linarith,a.le,rfl⟩⟩
  refine ⟨r,p,fun s => ?_,ψ,w,e,z,c,γ,y,b⟩
  intro E
  have u : q^2*E = _ := scaled_five_energy hq hg p s
  rw [u]
  unfold r
  ring


theorem alongCurrent_examples :
    alongCurrent (rotatedPair 1 (π/4)) (meridian 1 0 0) 0 = 0 ∧
    alongCurrent (rotatedPair 1 0) (sweptCircle 2 (π/2)) 0 ^ 2 = 4 := by
  constructor
  · have h := meridian_orthogonal (rotatedPair_dirac one_ne_zero 1 (π/4))
      (rotatedPair_smooth _ _) (rotatedPair_zero one_ne_zero _ _)
      ((rotatedPair_charge _ _ 0).trans_ne one_ne_zero)
      ((meridian_nullTrack 1).2 0).2.1
    unfold alongCurrent
    simpa only [mul_comm] using h
  have e : RadialDensity (rotatedPair 1 0) 0 := by
    intro x w a b k
    rw [rotatedPair_density,rotatedPair_density]
    exact radial_lossClock _ _ x w a b k
  obtain ⟨p,v⟩ := tilted_launch 1 (π/2)
  have j := round_track_transverse one_ne_zero (rotatedPair_dirac one_ne_zero 1 0)
    (rotatedPair_smooth _ _) (rotatedPair_zero one_ne_zero _ _)
    ((rotatedPair_charge _ _ 0).trans_ne one_ne_zero) (round_zero_shell e) p 0
  rw [v,sweptCircle_start,tiltedCircle_den,cos_pi_div_two,add_zero] at j
  norm_num [mul_pow,div_pow] at j
  linarith


/-- One isolated spot cannot substitute for the accumulation
hypothesis. Even the entire initial column agrees for all
masses. The same sampling path would give a wrong answer. -/
theorem meridian_wrong_mass {n : ℝ} (hm : 0 < m) (hn : 0 < n) (ne : n ≠ m) :
    (∀ x : Spacetime, x 0 = 0 → rotatedPair n (π/4) x = rotatedPair m (π/4) x) ∧
      NullAt (rotatedPair n (π/4)) (meridian m 0 0 0) ∧
      ∀ᶠ r in 𝓝[≠] (0:ℝ), ¬NullAt (rotatedPair n (π/4)) (meridian m 0 0 r) := by
  have a (x : Spacetime) (h : x 0 = 0) :
      rotatedPair n (π/4) x = rotatedPair m (π/4) x := by
    simp [rotatedPair,hopfMix_apply,lossWave,h]
  have p := meridian_nullTrack m
  have w := a (meridian m 0 0 0) rfl
  refine ⟨a,?_,?_⟩
  · have k := (p.2 0).2
    rw [NullAt,w]
    exact k
  apply not_frequently.mp
  intro e
  have y (l : ℝ) (h : 0 < l)
      (b : ∃ᶠ r in 𝓝[≠] (0:ℝ), NullAt (rotatedPair l (π/4)) (meridian m 0 0 r)) :
      pathSpeed (meridian m 0 0) 0 ^ 2 -
        alongCurrent (rotatedPair l (π/4)) (meridian m 0 0) 0 ^ 2 = l ^ 2 := by
    have j : RadialDensity (rotatedPair l (π/4)) 0 := by
      intro x w u v k
      rw [rotatedPair_density,rotatedPair_density]
      exact radial_lossClock _ _ x w u v k
    have c := round_spot_transverse h.ne' (rotatedPair_dirac one_ne_zero l (π/4))
      (rotatedPair_smooth _ _) (rotatedPair_zero one_ne_zero _ _)
      ((rotatedPair_charge _ _ 0).trans_ne one_ne_zero) (round_zero_shell j) (p.1 0)
      (b.mono fun _ y => ⟨rfl,y⟩)
    simpa only [meridian_den,mul_div_cancel_right₀ _ (two_ne_zero (α := ℝ))] using c.2.2.2
  have k := y n hn e
  have j := y m hm (Eventually.of_forall fun r => (p.2 r).2).frequently
  rw [alongCurrent,w] at k
  exact ne ((sq_eq_sq₀ hn.le hm.le).mp (k.symm.trans j))

end Zitter.SelfField
