/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAngularVolume

/-!
# The Cartesian probability and the Coulomb-weighted norm in a stretched wave
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

theorem norm_scalar (z : ℂ) (u : Column) :
    waveCurrent (z • u) 0 = ‖z‖ ^ 2 * waveCurrent u 0 := by
  change (star (z • u) ⬝ᵥ (z • u)).re = ‖z‖ ^ 2 * (star u ⬝ᵥ u).re
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_smul,RCLike.star_def,
    Complex.conj_mul',smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem norm_pole (flip : Bool) (P Q : ℝ → ℝ) (x : Position) :
    waveCurrent (spinor P Q (pole flip) x) 0 = radialNorm P Q ‖x‖ := by
  cases flip with
  | false => exact (norms_3d P Q x).1
  | true =>
    simp [spinor,pole,slash, A,standardCoeffs, waveCurrent,radialNorm,
      Fin.sum_univ_four,Fin.sum_univ_three,Complex.mul_re,Complex.mul_im,Complex.real_smul,
      Matrix.vecHead,Matrix.vecTail,dotProduct,EuclideanSpace.real_norm_sq_eq]
    ring

theorem stretched_density (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) (x : Position) :
    waveCurrent (stretched l flip P Q x) 0 = ‖winding l x‖ ^ 2 * radialNorm P Q ‖x‖ := by
  rw [stretched,norm_scalar,norm_pole]

theorem stretched_probability (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) :
    probability (stretched l flip P Q) = angularNorm l * weight P Q ∧
    (∫ x, waveCurrent (stretched l flip P Q x) 0 / ‖x‖) =
      angularNorm l * ∫ r in Ioi (0 : ℝ), density P Q r / r := by
  simp_rw [probability,weight,stretched_density,mul_div_assoc]
  constructor
  · rw [angular_volume]
    exact congrArg (angularNorm l * ·) (setIntegral_congr_fun measurableSet_Ioi
      (fun r hr => radialNorm_scale P Q hr))
  rw [angular_volume l (fun r => radialNorm P Q r / r)]
  exact congrArg (angularNorm l * ·) (setIntegral_congr_fun measurableSet_Ioi
    (fun r hr => by rw [← mul_div_assoc,radialNorm_scale P Q hr]))

end Zitter.BoundElectron
