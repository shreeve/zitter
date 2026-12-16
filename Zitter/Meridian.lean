/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SphereRates

/-!
# Counterrotation gives a single oscillation in each coordinate

Combining opposite phase rates produces a real sine and cosine
law after projection to any fixed linear combination. On the unit
sphere this also describes the actual spatial coordinates.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {γ : ℝ → Spacetime} {m V R s t r ω : ℝ}
variable {a b c d u v z : ℂ} {U W : ℝ → ℂ}
variable {φ : ℝ}

theorem helixPhase_split (m t : ℝ) :
    helixPhase m t = ↑(cos (m*t)) + ↑(sin (m*t))*Complex.I := by
  rw [helixPhase,← Complex.re_add_im (Complex.exp _),Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem counter_phase (hm : m ≠ 0)
    (p : ∀ t, HasDerivAt U (↑m * Complex.I * U t) t)
    (q : ∀ t, HasDerivAt W (↑(-m) * Complex.I * W t) t)
    (u v : ℂ) (s t : ℝ) :
    let B := fun r => u * U r + v * W r
    B (s+t) = ↑(cos (m*t)) * B s + ↑(sin (m*t)) * B (s+π/(2*m)) := by
  intro B
  have e : m * (π/(2*m)) = π/2 := by field_simp
  unfold B
  rw [phase_evolve p s t,phase_evolve q s t,phase_evolve p s (π/(2*m)),
    phase_evolve q s (π/(2*m))]
  simp only [helixPhase_split,neg_mul,e,cos_neg,sin_neg,cos_pi_div_two,sin_pi_div_two,
    Complex.ofReal_neg,Complex.ofReal_zero,Complex.ofReal_one]
  ring

theorem counter_coordinates (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hm : m ≠ 0)
    (p : ∀ s, HasDerivAt (fun t => hopfLinear a b (γ t))
        (↑m * Complex.I * hopfLinear a b (γ s)) s ∧
      HasDerivAt (fun t => hopfLinear c d (γ t))
        (↑(-m) * Complex.I * hopfLinear c d (γ s)) s)
    (s t : ℝ) :
    hopfU (γ (s+t)) = ↑(cos (m*t)) * hopfU (γ s) +
      ↑(sin (m*t)) * hopfU (γ (s+π/(2*m))) ∧
    hopfV (γ (s+t)) = ↑(cos (m*t)) * hopfV (γ s) +
      ↑(sin (m*t)) * hopfV (γ (s+π/(2*m))) := by
  have e := counter_phase hm (fun t => (p t).1) (fun t => (p t).2)
  constructor
  · simp only [unitary_inverse_u mix]
    exact e (star a) (star c) s t
  simp only [unitary_inverse_v mix]
  exact e (star b) (star d) s t

theorem sphere_height_pair (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (hm : m ≠ 0) (s : ℝ) :
    ‖hopfV (γ s)‖ ^ 2 + ‖hopfV (γ (s+π/(2*m)))‖ ^ 2 = 1 := by
  obtain ⟨ε,_,e⟩ := unitary_track_chart mix path
  rw [e,e,massTurn_half hm,Complex.neg_re]
  ring

theorem sphere_height_im (h : ∀ s, lossDen (γ s) = 2) (s : ℝ) :
    (hopfV (γ s)).re = 0 ∧ ‖hopfV (γ s)‖ ^ 2 = (hopfV (γ s)).im^2 := by
  have e : (hopfV (γ s)).re = 0 := by
    have a := hopf_scale (γ s)
    rw [h] at a
    linarith
  exact ⟨e,by rw [Complex.sq_norm,Complex.normSq_apply,e]; ring⟩

theorem circle_perpendicular {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (hm : m ≠ 0) :
    ∃ s : ℝ, cos (m*s) = y ∧ sin (m*s) = -x := by
  let z : ℂ := ⟨y,-x⟩
  have k : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change y*y + -x*(-x) = _
    nlinarith
  refine ⟨z.arg/m,?_⟩
  rw [mul_div_cancel₀ _ hm]
  have a := Complex.norm_mul_cos_arg z
  have b := Complex.norm_mul_sin_arg z
  rw [k,one_mul] at a b
  exact ⟨a,b⟩

theorem counter_equator (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ) (hm : m ≠ 0)
    (h : ∀ s, lossDen (γ s) = 2) (p : ∀ s, HasDerivAt (fun t => hopfLinear a b (γ t))
        (↑m * Complex.I * hopfLinear a b (γ s)) s ∧
      HasDerivAt (fun t => hopfLinear c d (γ t))
        (↑(-m) * Complex.I * hopfLinear c d (γ s)) s) :
    ∃ s : ℝ, hopfV (γ s) = 0 ∧ hopfV (γ (s+π/(2*m))) = Complex.I := by
  let τ := π/(2*m)
  let y := fun s => (hopfV (γ s)).im
  have sq : y 0 ^ 2 + y τ ^ 2 = 1 := by
    have e := sphere_height_pair mix path hm 0
    rwa [zero_add,(sphere_height_im h _).2,(sphere_height_im h _).2] at e
  obtain ⟨s,u,v⟩ := circle_perpendicular sq hm
  have e (t) : y t = cos (m*t)*y 0 + sin (m*t)*y τ := by
    have w := (counter_coordinates mix hm p 0 t).2
    rw [zero_add,zero_add] at w
    unfold y
    rw [w,Complex.add_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul]
  refine ⟨s,Complex.ext (sphere_height_im h _).1 ?_,Complex.ext (sphere_height_im h _).1 ?_⟩
  · change y s = 0
    rw [e,u,v]
    ring
  change y (s+τ) = 1
  rw [e,mul_add,show m*τ = π/2 by unfold τ;field_simp,
    cos_add_pi_div_two,sin_add_pi_div_two,u,v]
  nlinarith

/-!
## The pole-to-pole family

On the unit sphere the two opposite phases make the three
spatial coordinates oscillate at the mass frequency. Their
joint motion is uniform on a meridian.
-/

/-- Uniform motion on the great circle in the vertical plane at
azimuth φ, crossing the equator northward at time s for m positive. -/
def meridian (m φ s t : ℝ) : Spacetime :=
  ![t,cos (m*(t-s))*cos φ,cos (m*(t-s))*sin φ,sin (m*(t-s))]

theorem meridian_start (m φ s : ℝ) :
    meridian m φ s s = ![s,cos φ,sin φ,0] := by simp [meridian]

theorem meridian_pole (hm : m ≠ 0) (φ s : ℝ) :
    meridian m φ s (s+π/(2*m)) = ![s+π/(2*m),0,0,1] := by
  rw [meridian,add_sub_cancel_left,show m*(π/(2*m)) = π/2 by field_simp]
  simp

theorem meridian_den (m φ s t : ℝ) :
    lossDen (meridian m φ s t) = 2 := by
  simp [lossDen,meridian]
  linear_combination cos (m*(t-s))^2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq (m*(t-s))

theorem meridian_coords (m φ s t : ℝ) :
    hopfU (meridian m φ s t) = ↑(cos (m*(t-s))) * helixPhase φ 1 ∧
    hopfV (meridian m φ s t) = ↑(sin (m*(t-s))) * Complex.I := by
  rw [hopfU,hopfV,meridian_den]
  constructor <;> apply Complex.ext <;>
    simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul,helixPhase,mul_one,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.I_re,Complex.I_im] <;>
    simp [meridian]

theorem meridian_nonlevel (hm : m ≠ 0) (φ s ρ h ω r : ℝ) :
    meridian m φ s ≠ levelRing ρ h ω r := by
  intro e
  have a := congrFun (congrFun e s) 3
  have b := congrFun (congrFun e (s+π/(2*m))) 3
  rw [meridian_start] at a
  rw [meridian_pole hm] at b
  exact zero_ne_one ((show (0:ℝ) = h from a).trans (show (1:ℝ) = h from b).symm)

theorem counter_meridian (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ) (hm : m ≠ 0)
    (h : ∀ s, lossDen (γ s) = 2) (p : ∀ s, HasDerivAt (fun t => hopfLinear a b (γ t))
        (↑m * Complex.I * hopfLinear a b (γ s)) s ∧
      HasDerivAt (fun t => hopfLinear c d (γ t))
        (↑(-m) * Complex.I * hopfLinear c d (γ s)) s) :
    ∃ φ s, γ = meridian m φ s := by
  obtain ⟨r,a,b⟩ := counter_equator mix path hm h p
  have k := hopf_coordinates (γ r)
  rw [a,norm_zero] at k
  have z : ‖hopfU (γ r)‖ = 1 := by
    nlinarith [norm_nonneg (hopfU (γ r))]
  have d : hopfU (γ r) = helixPhase (hopfU (γ r)).arg 1 := by
    have e := Complex.norm_mul_exp_arg_mul_I (hopfU (γ r))
    rw [z,Complex.ofReal_one,one_mul] at e
    rwa [helixPhase,mul_one,eq_comm]
  have y := hopf_coordinates (γ (r+π/(2*m)))
  rw [b,Complex.norm_I,one_pow,add_eq_right,sq_eq_zero_iff,norm_eq_zero] at y
  refine ⟨(hopfU (γ r)).arg,r,?_⟩
  funext t
  obtain ⟨u,v⟩ := counter_coordinates mix hm p r (t-r)
  rw [add_sub_cancel,y,mul_zero,add_zero,d] at u
  rw [add_sub_cancel,a,mul_zero,zero_add,b] at v
  obtain ⟨j,l⟩ := meridian_coords m (hopfU (γ r)).arg r t
  rw [← j] at u
  rw [← l] at v
  have q := hopfPoint_inverse (γ t)
  rw [(path.2 t).1,u,v] at q
  exact q.symm.trans (hopfPoint_inverse (meridian m (hopfU (γ r)).arg r t))

end Zitter.SelfField
