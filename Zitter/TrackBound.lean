/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ColumnScale

/-!
# Expressing the penalty through a measurable dipole

At strength five the sum of the squared axial dipoles a
quarter cycle apart measures the mixing. Use the z component
of the integral of x cross j divided by the number charge.
The additional factor q/2 for a physical moment is separate.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q m P t g V : ℝ} {γ : ℝ → Spacetime} {a b c d : ℂ}

theorem unitary_dipole_phase (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (m s : ℝ) :
    3 * (∫ y, dipoleDensity (hopfMix m a b c d) s y) = -2*(massTurn (star b*d) m s).re := by
  have e (u : ℂ) : u * (2 * star b * d) = 2 * (star b*d*u) := by ring
  rw [unitary_dipole mix,unitary_origin mix,e,massTurn,Complex.mul_re]
  simp

theorem unitary_dipole_pair (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hm : m ≠ 0) (s : ℝ) :
    let D := fun t => ∫ y, dipoleDensity (hopfMix m a b c d) t y
    (D s)^2 + (D (s+π/(4*m)))^2 = 4*‖b*d‖^2/9 := by
  intro D
  have a := unitary_dipole_phase mix m s
  have e := unitary_dipole_phase mix m (s+π/(4*m))
  rw [massTurn_quarter hm,Complex.mul_I_re] at e
  have n := massTurn_norm (star b*d) m s
  rw [norm_mul,norm_star,← norm_mul] at n
  rw [← n,Complex.sq_norm,Complex.normSq_apply]
  unfold D
  nlinarith [congrArg (fun t : ℝ => t ^ 2) a,congrArg (fun t : ℝ => t ^ 2) e]

theorem round_five_data (hg : |g| = 5)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) :
    ∃ a b c d : ℂ, !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (∀ x, NullAt (hopfMix m a b c d) x ↔ NullAt ψ x) ∧ ∀ s,
      ((∫ y, dipoleDensity ψ s y) / chargeAt ψ t)^2 =
        (∫ y, dipoleDensity (hopfMix m a b c d) s y)^2 := by
  obtain ⟨φ,p,e,u,w,v,k,n,_,l⟩ := round_rescale eq hψ zero charge shell
  rcases le_total 0 g with y|y
  · rw [abs_of_nonneg y] at hg
    rw [hg] at e w
    obtain ⟨a,b,c,d,h,z⟩ := hopf_five_round e u w v k
    rw [z] at n l
    exact ⟨a,b,c,d,h,n,fun s => by rw [l]⟩
  rw [abs_of_nonpos y] at hg
  obtain ⟨f,b⟩ := hopf_flip_full e u w
  rw [hg] at f b
  obtain ⟨a,b,c,d,h,z⟩ := hopf_five_round f (flip_smooth u) b ((flip_charge φ t).trans v)
    (P := p) (fun x hx j => (flip_density _).trans (k x hx j))
  refine ⟨a,b,c,d,h,fun x => ?_,fun s => ?_⟩
  · rw [← z,NullAt_flip]
    exact n x
  rw [← z,flip_dipole_integral,l,neg_sq]

theorem round_track_mix (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ) :
    ∃ a b c d : ℂ, !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      NullTrack (hopfMix m a b c d) γ ∧ ∀ s,
      ((∫ y, dipoleDensity ψ s y) / chargeAt ψ t)^2 =
        (∫ y, dipoleDensity (hopfMix m a b c d) s y)^2 := by
  have hg := (round_track_strength hm eq hψ zero charge shell path).2
  obtain ⟨a,b,c,d,h,n,p⟩ := round_five_data hg eq hψ zero charge shell
  exact ⟨a,b,c,d,h,⟨path.1,fun s => ⟨(path.2 s).1,(n _).mpr (path.2 s).2⟩⟩,p⟩

/-!
## Sharp speed cap for tracking a flash

The density need only be constant on the unit sphere at one
time. The charge need only be nonzero on that slice. Neither
the angular speed nor the shape of the path is prescribed.
-/

theorem round_track_dipole_bound (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) (s : ℝ) :
    let D := fun r => (∫ y, dipoleDensity ψ r y) / chargeAt ψ t
    2*m + 9*V/16 * ((D s)^2 + (D (s+π/(4*m)))^2) ≤ (1+√2)*V := by
  intro D
  obtain ⟨a,b,c,d,h,k,r⟩ := round_track_mix hm.ne' eq hψ zero charge shell path
  unfold D
  rw [r,r,unitary_dipole_pair h hm.ne' s]
  linear_combination unitary_track_penalty h k cap

theorem round_track_bound (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ)
    (cap : ∀ s, pathSpeed γ s ≤ V) :
    q ≠ 0 ∧ |g| = 5 ∧ 2*m ≤ (1+√2)*V ∧
      (2*m = (1+√2)*V →
        (∀ s, (∫ y, dipoleDensity ψ s y) = 0) ∧
        ∃ ω φ, (ω = 2*m ∨ ω = -(2*m)) ∧ γ = levelRing (√2-1) 0 ω φ) := by
  obtain ⟨hq,hg⟩ := round_track_strength hm.ne' eq hψ zero charge shell path
  obtain ⟨a,b,c,d,h,k,r⟩ := round_track_mix hm.ne' eq hψ zero charge shell path
  refine ⟨hq,hg,unitary_track_bound h k cap,fun e =>
    ⟨fun s => ?_,unitary_inner_circle h k cap hm e⟩⟩
  have y := (unitary_track_extreme h k cap hm e).1
  have z := unitary_dipole_phase h m s
  have u : star b*d = 0 := by rcases mul_eq_zero.mp y with w|w <;> simp [w]
  rw [u,massTurn,zero_mul,Complex.zero_re,mul_zero] at z
  have j := r s
  rw [(mul_eq_zero.mp z).resolve_left (by norm_num),zero_pow (by decide : 2 ≠ 0)] at j
  exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp j)).resolve_right charge

theorem track_cap_iff (m V : ℝ) : 2*m ≤ (1+√2)*V ↔ 2*m*(√2-1) ≤ V := by
  have a : (0:ℝ) < 1+√2 := by positivity
  have b : (1+√2)*(√2-1) = 1 := by
    linear_combination sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have y : (1+√2)*(2*m*(√2-1)) = 2*m := by rw [mul_left_comm,b,mul_one]
  exact (show 2*m ≤ (1+√2)*V ↔ (1+√2)*(2*m*(√2-1)) ≤ (1+√2)*V by rw [y]).trans
    (mul_le_mul_iff_right₀ a)

theorem rotated_zero_peak (hm : 0 < m) (V : ℝ) :
    (∃ γ, NullTrack (rotatedPair m 0) γ ∧ ∀ s, pathSpeed γ s ≤ V) ↔ 2*m*(√2-1) ≤ V := by
  constructor
  · rintro ⟨γ,p,h⟩
    exact (track_cap_iff m V).mp (unitary_track_bound (unitary_rotation 0) p h)
  intro e
  obtain ⟨γ,p,h⟩ := rotated_zero_all_speeds hm e
  exact ⟨γ,p,fun s => (h s).le⟩

end Zitter.SelfField
