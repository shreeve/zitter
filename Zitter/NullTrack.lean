/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TiltedCircle

/-!
# Rotation of the whole tilted circle

Each angle on the initial fibre generates a horizontal
circle under rotation about the vertical axis. All these
paths have a null reading at every instant under the same
wave at angular speed 2m.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q m g t s b : ℝ} {f : ℝ → ℝ} {γ : ℝ → Spacetime}

/-- Rotate the spatial part of the initial tilted circle.
The first parameter is the angular rate about the vertical axis. -/
def sweptCircle (ω θ t : ℝ) : Spacetime :=
  ![t,(1+√2*cos θ)*cos (ω*t) - sin θ*sin (ω*t),
    (1+√2*cos θ)*sin (ω*t) + sin θ*cos (ω*t),-sin θ]

theorem sweptCircle_start (ω θ : ℝ) : sweptCircle ω θ 0 = tiltedCircle θ 0 := by
  simp [sweptCircle,tiltedCircle]

theorem sweptCircle_zero (θ t : ℝ) : sweptCircle 0 θ t = tiltedCircle θ t := by
  simp [sweptCircle,tiltedCircle]

theorem sweptCircle_quarter (hω : ω ≠ 0) (θ : ℝ) :
    sweptCircle ω θ (π/(2*ω)) = ![π/(2*ω),-sin θ,1+√2*cos θ,-sin θ] := by
  simp [sweptCircle,show ω*(π/(2*ω)) = π/2 by field_simp]

theorem sweptCircle_level (θ : ℝ) :
    ∃ φ : ℝ, levelRatio (√2+cos θ) (-sin θ) φ = -1 ∧
      ∀ ω, sweptCircle ω θ = levelRing (√2+cos θ) (-sin θ) ω φ := by
  let z : ℂ := ⟨1+√2*cos θ,sin θ⟩
  have a : ‖z‖ = √2+cos θ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (tiltedCircle_radius θ).le,← Complex.normSq_eq_norm_sq]
    simpa only [Complex.normSq_apply,sq,z] using tiltedCircle_horizontal θ
  have b : (√2+cos θ)*cos z.arg = 1+√2*cos θ := by
    rw [← a,Complex.norm_mul_cos_arg]
  have d : (√2+cos θ)*sin z.arg = sin θ := by
    rw [← a,Complex.norm_mul_sin_arg]
  have e (ω) : sweptCircle ω θ = levelRing (√2+cos θ) (-sin θ) ω z.arg := by
    funext t
    simp only [sweptCircle,levelRing,cos_add,sin_add]
    congr 2
    · linear_combination -cos (ω*t)*b + sin (ω*t)*d
    congr 2
    linear_combination -sin (ω*t)*b - cos (ω*t)*d
  refine ⟨z.arg,?_,e⟩
  have k := (levelRing_projection (tiltedCircle_radius θ) (-sin θ) 0 z.arg 0).2.2
  rw [← e,sweptCircle_start,tiltedCircle_ratio,ringPoint_zero] at k
  exact k.symm

theorem sweptCircle_null (m θ t : ℝ) :
    NullAt (rotatedPair m 0) (sweptCircle (2*m) θ t) := by
  obtain ⟨φ,b,d⟩ := sweptCircle_level θ
  obtain ⟨e,_,w⟩ := levelRing_projection (tiltedCircle_radius θ) (-sin θ) (2*m) φ t
  rw [rotated_zero_locus,d,w,e,b]
  exact .inr (by simp [ringPoint])

/-!
## Motion along a rotating null set

Allow the parameter on the moving tilted circle to change
in time. The velocity now includes a component along the
fibre. A sum of two squares gives the total speed.
-/

theorem sweptCircle_deriv (ω : ℝ) (d : HasDerivAt f b t) :
    let A := -√2 * sin (f t) * b - sin (f t)*ω
    let B := cos (f t) * b + (1+√2*cos (f t))*ω
    HasDerivAt (fun r => sweptCircle ω (f r) r)
      ![1,A*cos (ω*t)-B*sin (ω*t),A*sin (ω*t)+B*cos (ω*t),-cos (f t)*b] t := by
  intro A B
  have e := ((hasDerivAt_id' t).const_mul ω)
  have h := (d.cos.const_mul (√2)).const_add 1
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_id' t
  · change HasDerivAt (fun r => (1+√2*cos (f r))*cos (ω*r) - sin (f r)*sin (ω*r))
      (A*cos (ω*t)-B*sin (ω*t)) t
    convert (h.mul e.cos).sub (d.sin.mul e.sin) using 1
    unfold A B
    ring
  · change HasDerivAt (fun r => (1+√2*cos (f r))*sin (ω*r) + sin (f r)*cos (ω*r))
      (A*sin (ω*t)+B*cos (ω*t)) t
    convert (h.mul e.sin).add (d.sin.mul e.cos) using 1
    unfold A B
    ring
  change HasDerivAt (fun r => -sin (f r)) (-cos (f t)*b) t
  rw [neg_mul]
  exact d.sin.neg

private theorem rotation_square (u v x : ℝ) :
    (u*cos x-v*sin x)^2+(u*sin x+v*cos x)^2 = u^2+v^2 := by
  linear_combination (u^2+v^2)*sin_sq_add_cos_sq x

theorem sweptCircle_speed_sq (ω : ℝ) (d : HasDerivAt f b t) :
    pathSpeed (fun r => sweptCircle ω (f r) r) t ^ 2 = b^2 + (b+ω*(√2+cos (f t)))^2 := by
  rw [pathSpeed,(sweptCircle_deriv ω d).deriv,radius3_sq,Fin.sum_univ_three]
  simp only [Fin.reduceSucc, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  rw [rotation_square]
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linear_combination (2*b^2 + 2*√2*b*ω + ω^2) * sin_sq_add_cos_sq (f t) +
    (b^2*sin (f t)^2 + ω^2*(cos (f t)^2-1)) * h

/-!
## Null sampling paths and their speed

A sampling path is allowed to have any speed, and may move
along a fibre while the whole fibre rotates. An actual
current curve can coincide with such a path at a point but
must be transverse there for nonzero mass.
-/

/-- A differentiable path, parametrized by coordinate time, that
samples nonzero lightlike current. The speed is left free. -/
def NullTrack (ψ : Spinor) (γ : ℝ → Spacetime) : Prop :=
  Differentiable ℝ γ ∧ ∀ t, γ t 0 = t ∧ NullAt ψ (γ t)

theorem nullTrack_flip :
    NullTrack (fun w => sectorFlip (ψ w)) γ ↔ NullTrack ψ γ := by
  simp only [NullTrack,NullAt_flip]

theorem nullTrack_examples (ψ : Spinor) (γ : ℝ → Spacetime) :
    ¬NullTrack 0 γ ∧ (∀ x, ¬NullTrack ψ (fun _ => x)) ∧
      NullTrack (lossClock 0) (zitterPos (-1)) := by
  refine ⟨fun h => ?_,fun x h => ?_,?_,fun t => ?_⟩
  · simpa [waveCurrent] using (h.2 0).2.1
  · exact zero_ne_one ((h.2 0).1.symm.trans (h.2 1).1)
  · exact fun t => (hasDerivAt_zitterPos (by norm_num : (-1:ℝ) ≠ 0) t).differentiableAt
  exact ⟨rfl,(massless_equator t).1.2.1,(massless_equator t).2.1⟩

theorem swept_nullTrack (m : ℝ) (d : Differentiable ℝ f) :
    NullTrack (rotatedPair m 0) (fun r => sweptCircle (2*m) (f r) r) :=
  ⟨fun r => (sweptCircle_deriv _ (d r).hasDerivAt).differentiableAt,
    fun r => ⟨rfl,sweptCircle_null m (f r) r⟩⟩

theorem tilted_launch (m θ : ℝ) :
    NullTrack (rotatedPair m 0) (sweptCircle (2*m) θ) ∧
    (∀ r, pathSpeed (sweptCircle (2*m) θ) r = |2 * m| * (√2+cos θ)) := by
  refine ⟨swept_nullTrack m (differentiable_const _),fun r => ?_⟩
  have a := sweptCircle_speed_sq (2*m) (hasDerivAt_const r θ)
  apply (sq_eq_sq₀
    (show 0 ≤ pathSpeed (sweptCircle (2*m) θ) r from norm_nonneg _)
    (mul_nonneg (abs_nonneg _) (tiltedCircle_radius θ).le)).mp
  simpa [mul_pow] using a

theorem nullTrack_transverse (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (track : NullTrack ψ γ) (s : ℝ) : ¬ CurrentStep ψ γ s :=
  hopf_spots_cross hm eq hψ zero charge (Eventually.of_forall (fun r =>
    (track.2 r).2)).frequently

end Zitter.SelfField
