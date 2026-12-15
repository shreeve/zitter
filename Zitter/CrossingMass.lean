/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TrackSpectrum

/-!
# Resolving the spot velocity along and across a fibre

Even at a single accumulation point the part of the
velocity across the local fibre is fixed. The common phase
of the two coordinates controls the remaining component.
The charge normalization and the phase sign both drop out.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {s : ℝ} {a b c d u v z : ℂ}

private theorem preserve_product (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (u v x y : ℂ) :
    (a*u+b*v) * star (a*x+b*y) + (c*u+d*v) * star (c*x+d*y) =
      u * star x + v * star y := by
  obtain ⟨p,q,r⟩ := unitary_columns.mp mix
  have h : star b * a + star d * c = 0 := by
    simpa only [star_add,star_mul,star_star,star_zero] using congrArg star r
  simp only [star_add,star_mul']
  linear_combination u*star x*p + v*star y*q + v*star x*r + u*star y*h

theorem unitary_vertical_rate (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : DifferentiableAt ℝ γ s)
    (e : HasDerivAt (fun r => hopfLinear a b (γ r)) u s)
    (f : HasDerivAt (fun r => hopfLinear c d (γ r)) v s) :
    (u * star (hopfLinear a b (γ s)) + v * star (hopfLinear c d (γ s))).im =
      2 / lossDen (γ s) * (∑ i : Fin 3, hopfUnit (γ s) i.succ * deriv γ s i.succ) := by
  obtain ⟨x,y,p,q,_⟩ := hopf_metric h
  rw [e.unique ((p.const_mul a).add (q.const_mul b)),
    f.unique ((p.const_mul c).add (q.const_mul d)),hopfLinear,hopfLinear,
    preserve_product mix]
  exact hopf_vertical_rate h p q

private theorem phase_imaginary_half (h : ‖z‖ ^ 2 = 1 / 2) (l : ℝ) :
    (↑l * Complex.I * z * star z).im = l / 2 := by
  rw [mul_assoc,mul_comm z,← complex_sq_eq,h]
  norm_num [Complex.mul_im,mul_one_div]

private theorem speed_difference {R l b v : ℝ} (p : 0 < R)
    (e : l ^ 2 / 2 + (l - 2 * m) ^ 2 / 2 = (2 / R) ^ 2 * v ^ 2)
    (j : l / 2 + (l - 2 * m) / 2 = 2 / R * b) :
    v ^ 2 - b ^ 2 = (m * R / 2) ^ 2 := by
  field_simp at e j
  nlinarith [congrArg (fun x : ℝ => x^2) j]

theorem unitary_spot_transverse (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt (hopfMix m a b c d) (γ r)) :
    NullAt (hopfMix m a b c d) (γ s) ∧
    pathSpeed γ s ^ 2 - (∑ i : Fin 3, hopfUnit (γ s) i.succ * deriv γ s i.succ) ^ 2 =
      (m * lossDen (γ s) / 2) ^ 2 := by
  obtain ⟨n,l,f,k,e⟩ := unitary_spot_motion mix h spots
  obtain ⟨x,y,_⟩ := unitary_null_values mix n
  have j := unitary_vertical_rate mix h f k
  rw [Complex.add_im,phase_imaginary_half x,phase_imaginary_half y] at j
  rw [hopf_scale] at e
  exact ⟨n,speed_difference (lossDen_pos _) e j⟩

/-!
## Reading the mass from a transverse velocity

The local observation needs a differentiable sampling path
at the limit time only. On a nonzero lightlike current its
spatial velocity is a unit vector. The Pythagorean remainder
after projection onto this vector is the squared crossing speed.
The mass is in units set by the prescribed field length.
-/

/-- Dot product of the spatial sampling velocity with the
normalized current. This is a signed component at a null event. -/
def alongCurrent (ψ : Spacetime → Fin 4 → ℂ) (γ : ℝ → Spacetime) (s : ℝ) : ℝ :=
  ∑ i : Fin 3, currentRate (ψ (γ s)) i.succ * deriv γ s i.succ

theorem alongCurrent_fixed (ψ : Spinor) (x : Spacetime) (s : ℝ) :
    alongCurrent ψ (fun _ => x) s = 0 := by simp [alongCurrent]

theorem hopf_along_square
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (h : NullAt ψ (γ s)) :
    alongCurrent ψ γ s ^ 2 =
      (∑ i : Fin 3, hopfUnit (γ s) i.succ * deriv γ s i.succ) ^ 2 := by
  have b := (hopf_point_light eq hψ zero charge h.1).mp h
  rw [alongCurrent,hopf_point_rate eq hψ zero charge h.1]
  have y (i : Fin 3) : basis 0 i.succ = 0 := by simp [basis]
  simp only [Pi.add_apply,Pi.smul_apply,y,zero_add,smul_eq_mul,mul_assoc,
    ← Finset.mul_sum,mul_pow,b,one_mul]

theorem round_spot_transverse (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    q ≠ 0 ∧ |g| = 5 ∧ NullAt ψ (γ s) ∧
      pathSpeed γ s ^ 2 - alongCurrent ψ γ s ^ 2 = (m * lossDen (γ s) / 2) ^ 2 := by
  obtain ⟨hq,y⟩ := round_shell_strength hψ zero charge shell
  have k := y.resolve_left (spots_not_three hm eq hψ zero charge spots)
  obtain ⟨a,b,c,d,u,n,_⟩ := round_five_data k eq hψ zero charge shell
  obtain ⟨p,f⟩ := unitary_spot_transverse u h (m := m)
    (spots.mono fun _ h => ⟨h.1,(n _).mpr h.2⟩)
  have z := (n _).mp p
  refine ⟨hq,k,z,?_⟩
  rw [hopf_along_square eq hψ zero charge z,f]

theorem round_mass_from_crossing (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    m = 2 * √(pathSpeed γ s ^ 2 - alongCurrent ψ γ s ^ 2) / lossDen (γ s) := by
  have k := (round_spot_transverse hm.ne' eq hψ zero charge shell h spots).2.2.2
  have p := lossDen_pos (γ s)
  rw [k,sqrt_sq (by positivity)]
  field_simp

theorem round_track_transverse (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (path : NullTrack ψ γ) (s : ℝ) :
    pathSpeed γ s ^ 2 - alongCurrent ψ γ s ^ 2 = (m * lossDen (γ s) / 2) ^ 2 :=
  (round_spot_transverse hm eq hψ zero charge shell (path.1 s)
    (Eventually.of_forall path.2).frequently).2.2.2

end Zitter.SelfField
