/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PolynomialTrack

/-!
# A general harmonic ellipse

Neither equal axes, orthogonality, centering nor even
nondegeneracy is imposed. With z = exp(-iωt), multiplying
any of the three spatial coordinates by z gives a quadratic
polynomial in z.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {o u v : Space} {m ω t : ℝ} {a b c d : ℂ}

/-- A constant offset and one sinusoidal mode in arbitrary directions. -/
def ellipsePath (o u v : Space) (ω t : ℝ) : Spacetime :=
  slice t (o + cos (ω*t) • u + sin (ω*t) • v)

theorem ellipsePath_apply (o u v : Space) (ω t : ℝ) (i : Fin 3) :
    ellipsePath o u v ω t i.succ = o i + cos (ω*t) * u i + sin (ω*t) * v i := by
  fin_cases i <;> rfl

theorem ellipsePath_neg (o u v : Space) (ω : ℝ) :
    ellipsePath o u v (-ω) = ellipsePath o u (-v) ω := by
  funext t
  simp [ellipsePath,neg_mul]

theorem ellipse_horizontal (ρ h ω φ : ℝ) :
    levelRing ρ h ω φ = ellipsePath ![0,0,h] ![ρ*cos φ,ρ*sin φ,0]
      ![-ρ*sin φ,ρ*cos φ,0] ω := by
  funext t i
  fin_cases i <;> simp [ellipsePath,slice,levelRing,sin_add,cos_add] <;> ring

theorem ellipse_meridian (m φ s : ℝ) :
    meridian m φ s = ellipsePath 0 ![cos (m*s)*cos φ,cos (m*s)*sin φ,-sin (m*s)]
      ![sin (m*s)*cos φ,sin (m*s)*sin φ,cos (m*s)] m := by
  funext t i
  fin_cases i <;> simp [ellipsePath,slice,meridian,mul_sub,sin_sub,cos_sub] <;> ring

theorem ellipse_analytic (o u v : Space) (ω : ℝ) (i : Fin 4) :
    AnalyticOnNhd ℝ (fun t => ellipsePath o u v ω t i) univ := by
  intro t _
  cases i using Fin.cases with
  | zero => exact analyticAt_id
  | succ j =>
    simp only [ellipsePath_apply]
    have h : AnalyticAt ℝ (fun r => ω * r) t := analyticAt_const.mul analyticAt_id
    exact (analyticAt_const.add ((analyticAt_cos.comp h).mul analyticAt_const)).add
      ((analyticAt_sin.comp h).mul analyticAt_const)

theorem ellipse_coordinate_deriv (o u v : Space) (ω t : ℝ) (i : Fin 3) :
    HasDerivAt (fun r => ellipsePath o u v ω r i.succ)
      (ω * (-sin (ω*t)*u i + cos (ω*t)*v i)) t := by
  have h : HasDerivAt (fun r => ω*r) ω t := by simpa using (hasDerivAt_id' t).const_mul ω
  simp only [ellipsePath_apply]
  convert ((h.cos.mul_const (u i)).const_add (o i)).add (h.sin.mul_const (v i)) using 1
  ring

theorem ellipse_zero_speed (o u v : Space) (t : ℝ) : pathSpeed (ellipsePath o u v 0) t = 0 := by
  have h : Differentiable ℝ (ellipsePath o u v 0) :=
    differentiable_pi.mpr fun i r => (ellipse_analytic o u v 0 i r (mem_univ _)).differentiableAt
  apply (radius3_zero_iff _).mpr
  funext i
  simpa using (hasDerivAt_pi.mp (h t).hasDerivAt i.succ).unique
    (ellipse_coordinate_deriv o u v 0 t i)

open Polynomial

private theorem ringPoint_split (ω t : ℝ) :
    let z := ringPoint 1 ω t
    z * cos (ω*t) = (1 + z^2)/2 ∧ z * sin (ω*t) = -Complex.I*(1-z^2)/2 := by
  intro z
  have e : z = ↑(cos (ω*t)) - ↑(sin (ω*t))*Complex.I := by
    simp [z,ringPoint,helixPhase_split,neg_mul,sub_eq_add_neg]
  have h : z * (↑(cos (ω*t)) + ↑(sin (ω*t))*Complex.I) = 1 := by
    rw [← helixPhase_split]
    simpa [z,ringPoint,helixPhase_neg] using inv_mul_cancel₀ (helixPhase_ne ω t)
  constructor
  · linear_combination h/2 - z*e/2
  linear_combination -Complex.I*h/2 - Complex.I*z*e/2 +
    z*↑(sin (ω*t))*Complex.I_mul_I

/-- Quadratic Laurent numerator for one coordinate after multiplication by z. -/
private def coordPoly (o u v : Space) (i : Fin 3) : Polynomial ℂ :=
  C (o i : ℂ)*X + C ((u i : ℂ)/2)*(1+X^2) + C (-Complex.I*v i/2)*(1-X^2)

private theorem coordPoly_eval (o u v : Space) (ω t : ℝ) (i : Fin 3) :
    (coordPoly o u v i).eval (ringPoint 1 ω t) =
      ringPoint 1 ω t * ellipsePath o u v ω t i.succ := by
  obtain ⟨p,q⟩ := ringPoint_split ω t
  simp only [coordPoly,eval_mul,eval_pow,eval_C,eval_add,eval_sub,eval_X,eval_one,
    ellipsePath_apply,Complex.ofReal_add,Complex.ofReal_mul]
  linear_combination -↑(u i)*p - ↑(v i)*q

/-!
## The two possible oscillations of the squared radius vanish

First eliminate the second harmonic. This makes the two
sinusoidal vectors equally long and perpendicular. One power
of z now suffices to clear the denominator. The same polynomial
test then eliminates the fundamental harmonic, placing the
offset perpendicular to the circle.
-/

private theorem ellipsePoly_zero (o u v : Space) (i : Fin 3) :
    (coordPoly o u v i).eval 0 = ↑(u i)/2 - Complex.I*v i/2 := by
  simp [coordPoly,sub_eq_add_neg,neg_div]

theorem ellipse_axes (hm : 0 < m) (hω : 0 < ω)
    (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) (ellipsePath o u v ω)) :
    u ⬝ᵥ u = v ⬝ᵥ v ∧ u ⬝ᵥ v = 0 := by
  let Q := coordPoly o u v
  let P := X^2 + (Q 0 ^ 2 + Q 1 ^ 2 + Q 2 ^ 2)
  have p (t) : P.eval (ringPoint 1 ω t) =
      (X^2 : Polynomial ℂ).eval (ringPoint 1 ω t) * lossDen (ellipsePath o u v ω t) := by
    simp only [P,Q,eval_add,eval_pow,eval_X,coordPoly_eval,lossDen,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
    ring!
  have k (i : Fin 3) (t : ℝ) : (X*Q i).eval (ringPoint 1 ω t) =
      (X^2 : Polynomial ℂ).eval (ringPoint 1 ω t) * ellipsePath o u v ω t i.succ := by
    simp only [Q,eval_mul,eval_X,coordPoly_eval,pow_two,mul_assoc]
  have e := (unitary_track_polynomial hm hω mix path (by simp) p (k 0) (k 1) (k 2)).2
  simp only [P,Q,eval_add,eval_pow,eval_X,ellipsePoly_zero] at e
  have r := congrArg Complex.re e
  have j := congrArg Complex.im e
  norm_num [sq,Complex.mul_re,Complex.mul_im] at r j
  simp only [dotProduct,Fin.sum_univ_three]
  constructor
  · linear_combination 4*r
  linear_combination -2*j

theorem ellipse_den (o : Space) (ω t : ℝ)
    (e : u ⬝ᵥ u = v ⬝ᵥ v) (f : u ⬝ᵥ v = 0) :
    lossDen (ellipsePath o u v ω t) = 1 + o ⬝ᵥ o + u ⬝ᵥ u +
      2*cos (ω*t)*(o ⬝ᵥ u) + 2*sin (ω*t)*(o ⬝ᵥ v) := by
  have h := sin_sq_add_cos_sq (ω*t)
  change 1 + (ellipsePath o u v ω t (0 : Fin 3).succ ^ 2 +
    ellipsePath o u v ω t (1 : Fin 3).succ ^ 2 + ellipsePath o u v ω t (2 : Fin 3).succ ^ 2) = _
  simp only [dotProduct,Fin.sum_univ_three,ellipsePath_apply] at e f ⊢
  linear_combination (u 0^2+u 1^2+u 2^2)*h - sin (ω*t)^2*e +
    2*sin (ω*t)*cos (ω*t)*f

theorem ellipse_offset (hm : 0 < m) (hω : 0 < ω)
    (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) (ellipsePath o u v ω)) :
    o ⬝ᵥ u = 0 ∧ o ⬝ᵥ v = 0 := by
  obtain ⟨e,f⟩ := ellipse_axes hm hω mix path
  let Q := coordPoly o u v
  let P := C ((1 - o ⬝ᵥ o + u ⬝ᵥ u : ℝ) : ℂ)*X +
    C 2 * (C (o 0 : ℂ)*Q 0 + C (o 1 : ℂ)*Q 1 + C (o 2 : ℂ)*Q 2)
  have p (t) : P.eval (ringPoint 1 ω t) =
      (X : Polynomial ℂ).eval (ringPoint 1 ω t) * lossDen (ellipsePath o u v ω t) := by
    rw [ellipse_den o ω t e f]
    simp only [P,Q,eval_add,eval_mul,eval_C,eval_X,coordPoly_eval,ellipsePath_apply,
      dotProduct,Fin.sum_univ_three]
    push_cast
    ring
  have h (i : Fin 3) (t : ℝ) : (Q i).eval (ringPoint 1 ω t) =
      (X : Polynomial ℂ).eval (ringPoint 1 ω t) * ellipsePath o u v ω t i.succ := by
    rw [eval_X]
    exact coordPoly_eval o u v ω t i
  have a := (unitary_track_polynomial hm hω mix path (by simp) p (h 0) (h 1) (h 2)).2
  simp only [P,Q,eval_add,eval_mul,eval_C,eval_X,ellipsePoly_zero,mul_zero,zero_add] at a
  have r := congrArg Complex.re a
  have j := congrArg Complex.im a
  norm_num [Complex.mul_re,Complex.mul_im] at r j
  simp only [dotProduct,Fin.sum_univ_three]
  exact ⟨by linear_combination 2*r,by linear_combination -2*j⟩

end Zitter.SelfField
