/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VelocityResidual

/-!
# The tilted circle at the instant of a flash

The fibre η = -ξ has center (1,0,0), radius √2 and plane
Y = -Z. We parametrize its spatial part by an ordinary angle.
The two horizontal extrema have reciprocal distances from
the axis. The parameter t only selects a time slice.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {m t b : ℝ} {f : ℝ → ℝ}

/-- One of the two lightlike loci of the unmixed round wave at time zero.
At other times this names the same spatial points. -/
def tiltedCircle (θ t : ℝ) : Spacetime :=
  ![t,1+√2*cos θ,sin θ,-sin θ]

theorem tiltedCircle_examples (t : ℝ) :
    tiltedCircle 0 t = ![t,1+√2,0,0] ∧
    tiltedCircle π t = ![t,1-√2,0,0] ∧
    tiltedCircle (π/2) t = ![t,1,1,-1] := by
  simp [tiltedCircle,sub_eq_add_neg]

theorem tiltedCircle_radius (θ : ℝ) : 0 < √2+cos θ := by
  linarith [neg_one_le_cos θ,ring_endpoints.1]

theorem tiltedCircle_horizontal (θ : ℝ) :
    (1+√2*cos θ)^2 + sin θ^2 = (√2+cos θ)^2 := by
  linear_combination sin_sq_add_cos_sq θ +
    (cos θ^2-1)*sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem tiltedCircle_den (θ t : ℝ) :
    lossDen (tiltedCircle θ t) = 2*√2*(√2+cos θ) := by
  simp [lossDen,tiltedCircle]
  linear_combination tiltedCircle_horizontal θ + sin_sq_add_cos_sq θ -
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem tiltedCircle_coordinates (θ t : ℝ) :
    hopfV (tiltedCircle θ t) = -hopfU (tiltedCircle θ t) := by
  have a : 2 - lossDen (tiltedCircle θ t) = -(2 * tiltedCircle θ t 1) := by
    rw [tiltedCircle_den]
    simp [tiltedCircle]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [hopfV,hopfU,a]
  apply Complex.ext <;> simp [tiltedCircle,neg_div]

theorem tiltedCircle_modulus (θ t : ℝ) : ‖hopfU (tiltedCircle θ t)‖ ^ 2 = 1/2 := by
  have a := hopf_coordinates (tiltedCircle θ t)
  rw [tiltedCircle_coordinates,norm_neg] at a
  linarith

theorem tiltedCircle_ratio (θ t : ℝ) : hopfRatio (tiltedCircle θ t) = -1 := by
  have a : hopfU (tiltedCircle θ t) ≠ 0 := by
    intro e
    have k := tiltedCircle_modulus θ t
    rw [e,norm_zero] at k
    norm_num at k
  rw [hopfRatio,tiltedCircle_coordinates,neg_div,div_self a]

/-!
## Current direction on the tilted fibre

The normalized current along the fixed tilted circle is
cos(2mt) times its positive unit tangent for the identity
mixing. A rotation of the null locus has a separate velocity.
-/

theorem tiltedCircle_axis (θ t : ℝ) :
    √2 • hopfUnit (tiltedCircle θ t) = ![0,-√2*sin θ,cos θ,-cos θ] := by
  have a := lossDen_pos (tiltedCircle θ t)
  have d := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  funext i
  fin_cases i <;> simp only [Pi.smul_apply,smul_eq_mul,hopfUnit] <;>
    field_simp <;> rw [tiltedCircle_den] <;> simp [lossAxis,tiltedCircle]
  · linear_combination 2 * √2 * sin θ * d
  · linear_combination -2 * √2 * sin_sq_add_cos_sq θ
  · linear_combination -√2 * cos θ ^ 2 * d

theorem tiltedCircle_deriv (e : HasDerivAt f b t) :
    HasDerivAt (fun s => tiltedCircle (f s) s)
      (basis 0 + b • (√2 • hopfUnit (tiltedCircle (f t) t))) t := by
  rw [tiltedCircle_axis,hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun r : ℝ => r) (1 + b*0) t
    simpa using hasDerivAt_id' t
  · change HasDerivAt (fun r => 1+√2*cos (f r)) (0 + b*(-√2*sin (f t))) t
    convert (e.cos.const_mul (√2)).const_add 1 using 1
    ring
  · change HasDerivAt (fun r => sin (f r)) (0 + b*cos (f t)) t
    convert e.sin using 1
    ring
  · change HasDerivAt (fun r => -sin (f r)) (0 + b*(-cos (f t))) t
    convert e.sin.neg using 1
    ring

theorem tiltedCircle_speed (m θ t : ℝ) :
    hopfSpeed (rotatedPair m 0 (tiltedCircle θ t)) (tiltedCircle θ t) = cos (2*m*t) := by
  have d : 2 * star (hopfU (tiltedCircle θ t)) * hopfU (tiltedCircle θ t) = 1 := by
    rw [mul_assoc,← complex_sq_eq,tiltedCircle_modulus]
    norm_num
  rw [rotatedPair,unitary_speed (unitary_rotation _)]
  simp only [cos_zero,sin_zero,Complex.ofReal_one,Complex.ofReal_zero,neg_zero,hopfLinear_U,
    hopfLinear_V,tiltedCircle_coordinates,mul_neg,d,mul_one,Complex.neg_re,
    Complex.exp_ofReal_mul_I_re,neg_neg]
  rfl

/-!
## The tracer used in the two-path comparison

The initial tilted angle determines the starting position.
For nonzero mass only the angle along the fixed fibre changes.
The angle has a sinusoidal excursion, with no net rotation.
-/

/-- Integral curve on the tilted circle for nonzero mass.
Division by m makes the zero-mass formula inapplicable. -/
def tiltedTrace (m θ s : ℝ) : Spacetime :=
  tiltedCircle (θ + sin (2*m*s)/(2*m*√2)) s

theorem tiltedTrace_start (m θ : ℝ) : tiltedTrace m θ 0 = tiltedCircle θ 0 := by
  simp [tiltedTrace]

theorem tiltedTrace_half (hm : m ≠ 0) (θ : ℝ) :
    tiltedTrace m θ (π/(2*m)) = tiltedCircle θ (π/(2*m)) := by
  rw [tiltedTrace,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hm)]
  simp

theorem tiltedTrace_quarter (hm : m ≠ 0) (θ : ℝ) :
    tiltedTrace m θ (π/(4*m)) = tiltedCircle (θ+1/(2*m*√2)) (π/(4*m)) := by
  rw [tiltedTrace,show 2*m*(π/(4*m)) = π/2 by field_simp; ring,sin_pi_div_two]

theorem tiltedTrace_deriv (hm : m ≠ 0) (θ t : ℝ) :
    HasDerivAt (tiltedTrace m θ)
      (basis 0 + cos (2*m*t) • hopfUnit (tiltedTrace m θ t)) t := by
  have h : HasDerivAt (fun s => θ + sin (2*m*s)/(2*m*√2)) (cos (2*m*t)/√2) t := by
    convert ((((hasDerivAt_id' t).const_mul (2*m)).sin.div_const (2*m*√2)).const_add θ)
      using 1
    field_simp
  have d := tiltedCircle_deriv h
  rw [smul_smul,div_mul_cancel₀ _ (by positivity : √2 ≠ 0)] at d
  exact d

theorem rotated_zero_rate (m : ℝ) (w : Spacetime) :
    currentRate (rotatedPair m 0 w) =
      basis 0 + hopfSpeed (rotatedPair m 0 w) w • hopfUnit w :=
  hopf_point_rate (x := w) (ψ := rotatedPair m 0) (q := 1) (t := 0) (g := 5)
    (rotatedPair_dirac one_ne_zero m 0) (rotatedPair_smooth m 0)
    (rotatedPair_zero one_ne_zero m 0) ((rotatedPair_charge m 0 0).trans_ne one_ne_zero)
    (rotatedPair_density_pos m 0 w)

theorem tiltedCircle_rate (m θ t : ℝ) :
    currentRate (rotatedPair m 0 (tiltedCircle θ t)) =
      basis 0 + cos (2*m*t) • hopfUnit (tiltedCircle θ t) := by
  rw [rotated_zero_rate,tiltedCircle_speed]

theorem tiltedTrace_step (hm : m ≠ 0) (θ t : ℝ) :
    CurrentStep (rotatedPair m 0) (tiltedTrace m θ) t := by
  refine ⟨rfl,rotatedPair_density_pos m 0 (tiltedTrace m θ t),?_⟩
  have h : currentRate (rotatedPair m 0 (tiltedTrace m θ t)) =
      basis 0 + cos (2*m*t) • hopfUnit (tiltedTrace m θ t) :=
    tiltedCircle_rate m (θ + sin (2*m*t)/(2*m*√2)) t
  rw [h]
  exact tiltedTrace_deriv hm θ t

theorem tiltedTrace_zero_mass (θ t : ℝ) :
    ¬CurrentStep (rotatedPair 0 0) (tiltedTrace 0 θ) t := by
  have e : tiltedTrace 0 θ = tiltedCircle θ := by funext t; simp [tiltedTrace]
  rw [e]
  intro h
  have k := h.2.2
  rw [tiltedCircle_rate] at k
  have p := pathSpeed_hopf k
  have d : HasDerivAt (tiltedCircle θ) (basis 0 + (0:ℝ) • hopfUnit (tiltedCircle θ t)) t := by
    simpa only [zero_smul] using tiltedCircle_deriv (hasDerivAt_const t θ)
  rw [pathSpeed_hopf d] at p
  simp at p

end Zitter.SelfField
