/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Meridian

/-!
# Motion on a meridian and the current at a crossing

The meridional pattern moves at speed |m|. The local current
at every one of its flashes points at right angles to it.
A balanced real mixing realizes the full path.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {s r φ : ℝ} {a b c d : ℂ}

theorem meridian_deriv (m φ s t : ℝ) :
    let a := m*(t-s)
    HasDerivAt (meridian m φ s)
      ![1,-m*sin a*cos φ,-m*sin a*sin φ,m*cos a] t := by
  intro a
  have e := ((hasDerivAt_id' t).sub_const s).const_mul m
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_id' t
  · change HasDerivAt (fun r => cos (m*(r-s))*cos φ) (-m*sin a*cos φ) t
    convert e.cos.mul_const (cos φ) using 1
    unfold a
    ring
  · change HasDerivAt (fun r => cos (m*(r-s))*sin φ) (-m*sin a*sin φ) t
    convert e.cos.mul_const (sin φ) using 1
    unfold a
    ring
  change HasDerivAt (fun r => sin (m*(r-s))) (m*cos a) t
  convert e.sin using 1
  unfold a
  ring

theorem meridian_speed (m φ s t : ℝ) : pathSpeed (meridian m φ s) t = |m| := by
  apply (sq_eq_sq₀ (show 0 ≤ pathSpeed (meridian m φ s) t from norm_nonneg _) (abs_nonneg _)).mp
  rw [pathSpeed,(meridian_deriv m φ s t).deriv,radius3_sq,Fin.sum_univ_three,sq_abs]
  simp only [Fin.reduceSucc,Matrix.cons_val]
  linear_combination (m*sin (m*(t-s)))^2*sin_sq_add_cos_sq φ + m^2*sin_sq_add_cos_sq (m*(t-s))

theorem meridian_dot (m φ s t b : ℝ) :
    (∑ i : Fin 3, deriv (meridian m φ s) t i.succ *
      (basis 0 + b • hopfUnit (meridian m φ s t)) i.succ) = 0 := by
  rw [(meridian_deriv m φ s t).deriv,Fin.sum_univ_three]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hopfUnit,meridian_den]
  let a := m*(t-s)
  simp [meridian,lossAxis,basis]
  linear_combination -b*m*cos a*(cos a^2+2*sin a^2)/2 * sin_sq_add_cos_sq φ -
    b*m*cos a/2 * sin_sq_add_cos_sq a

theorem meridian_orthogonal
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (pos : 0 < waveCurrent (ψ (meridian m φ s r)) 0) :
    (∑ i : Fin 3, deriv (meridian m φ s) r i.succ *
      currentRate (ψ (meridian m φ s r)) i.succ) = 0 := by
  rw [hopf_point_rate eq hψ zero charge pos,meridian_dot]

theorem balanced_meridian (m t : ℝ) :
    let p := meridian m 0 0 t
    hopfLinear (cos (π/4)) (sin (π/4)) p = (↑(√2/2) : ℂ) * helixPhase m t ∧
    hopfLinear (-(sin (π/4) : ℂ)) (cos (π/4)) p = -(↑(√2/2) : ℂ) * helixPhase (-m) t := by
  obtain ⟨u,v⟩ := meridian_coords m 0 0 t
  rw [sub_zero,show helixPhase 0 1 = 1 by simp [helixPhase],mul_one] at u
  rw [sub_zero] at v
  simp only [hopfLinear,cos_pi_div_four,sin_pi_div_four,u,v,helixPhase_split,
    neg_mul,cos_neg,sin_neg,Complex.ofReal_neg]
  constructor <;> ring

theorem meridian_nullTrack (m : ℝ) :
    NullTrack (rotatedPair m (π/4)) (meridian m 0 0) := by
  refine ⟨fun s => (meridian_deriv _ _ _ s).differentiableAt,fun s => ⟨rfl,?_⟩⟩
  rw [NullAt,rotatedPair,hopfMix_apply,(balanced_meridian m s).1,(balanced_meridian m s).2]
  apply (lossWave_NullAt _ _ _ _).mpr
  have a : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  refine ⟨div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (helixPhase_ne _ _)) a,.inr ?_⟩
  have e : helixPhase (-m) s * helixPhase (2*m) s = helixPhase m s := by
    rw [helixPhase,helixPhase,helixPhase,← Complex.exp_add,← add_mul,← Complex.ofReal_add,
      show -m*s+2*m*s = m*s by ring]
  rw [massTurn,show meridian m 0 0 s 0 = s from rfl]
  change _ * helixPhase (2*m) s = _
  rw [div_mul_eq_mul_div,mul_assoc,e,neg_mul,neg_div]

/-!
## Classification at constant radius and speed

One uniform shell of density suffices at a single time.
At fixed distance from the field center a label of constant
speed must move either on a horizontal circle with a silent
axial dipole or on a meridian with maximal dipole amplitude.
The charge can have any finite nonzero normalization.
-/

theorem meridian_mixing (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (h : ∃ φ s, γ = meridian m φ s) : ‖b*d‖ = 1/2 := by
  obtain ⟨φ,s,rfl⟩ := h
  obtain ⟨ε,e,k⟩ := unitary_track_chart mix path
  have y : hopfV (meridian m φ s s) = 0 := by
    rw [(meridian_coords _ _ _ _).2,sub_self,mul_zero,sin_zero,Complex.ofReal_zero,zero_mul]
  have u := k s
  rw [y,norm_zero] at u
  have p := Complex.abs_re_le_norm (massTurn (ε * (star b*d)) m s)
  rw [massTurn_norm] at p
  have z : ‖ε*(star b*d)‖ = ‖b*d‖ := by
    rcases e with h|h <;> simp [h]
  rw [z] at p
  have w := unitary_second_column mix
  refine le_antisymm ?_ ?_
  · rw [norm_mul]
    nlinarith [sq_nonneg (‖b‖-‖d‖)]
  linarith [(abs_le.mp p).1]

theorem round_spherical_tracks (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ)
    (fixed : ∀ s, lossDen (γ s) = R) (speed : ∀ s, pathSpeed γ s = V) :
    let D := fun r => (∫ y, dipoleDensity ψ r y) / chargeAt ψ t
    ((∀ r, D r = 0) ∧ ∃ ρ h ω φ : ℝ, 0 < ρ ∧ (ρ-√2)^2+h^2 = 1 ∧ (ω = 2*m ∨ ω = -(2*m)) ∧
      V = 2*m*ρ ∧ γ = levelRing ρ h ω φ) ∨
    ((∀ s, (D s)^2 + (D (s+π/(4*m)))^2 = 1/9) ∧ R = 2 ∧ V = m ∧
      ∃ φ s, γ = meridian m φ s) := by
  intro D
  obtain ⟨a,b,c,d,k,u,p⟩ := round_track_mix hm.ne' eq hψ zero charge shell path
  have j (s) : (D s)^2 + (D (s+π/(4*m)))^2 = 4*‖b*d‖^2/9 := by
    unfold D
    rw [p,p]
    exact unitary_dipole_pair k hm.ne' s
  rcases sphere_rate_split k u fixed speed hm with ⟨e,w⟩|⟨rfl,rfl,w⟩
  · left
    refine ⟨fun s => ?_,pure_latitude k u e w speed hm⟩
    have f := j s
    rw [e,norm_zero] at f
    nlinarith [sq_nonneg (D (s+π/(4*m)))]
  right
  have a := counter_meridian k u hm.ne' fixed w
  have h := meridian_mixing k u a
  refine ⟨fun s => ?_,rfl,rfl,a⟩
  rw [j,h]
  norm_num

theorem round_pole_dipole (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ)
    (fixed : ∀ s, lossDen (γ s) = R) (speed : ∀ s, pathSpeed γ s = V)
    (axis : ∃ t, γ t 1 = 0 ∧ γ t 2 = 0) :
    let D := fun r => (∫ y, dipoleDensity ψ r y) / chargeAt ψ t
    (∀ s, (D s)^2 + (D (s+π/(4*m)))^2 = 1/9) ∧ R = 2 ∧ V = m ∧
      ∃ φ s, γ = meridian m φ s := by
  apply (round_spherical_tracks hm eq hψ zero charge shell path fixed speed).resolve_left
  rintro ⟨_,ρ,h,ω,φ,p,_,_,_,rfl⟩
  obtain ⟨s,g,w⟩ := axis
  change ρ*cos (ω*s+φ) = 0 at g
  change ρ*sin (ω*s+φ) = 0 at w
  have a := sin_sq_add_cos_sq (ω*s+φ)
  rw [(mul_eq_zero.mp g).resolve_left p.ne',(mul_eq_zero.mp w).resolve_left p.ne'] at a
  norm_num at a

end Zitter.SelfField
