/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RingTangency

/-!
# Local normalized overlap of the two Dirac blocks

Normalizing by density makes this complex number independent
of the common phase and amplitude. The zero at a node is only
a convention. The differential results require positive density.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

open Polynomial
variable {p p' : Polynomial ℂ}

variable {ω s b : ℝ} {n : ℕ}

variable {γ : ℝ → Spacetime}

/-- Twice the upper-lower overlap divided by number density. -/
def sectorContrast (v : Col) : ℂ := 2 * sectorOverlap v / ↑(waveCurrent v 0)

theorem sectorContrast_examples :
    sectorContrast 0 = 0 ∧ sectorContrast ![1,0,0,1] = 0 ∧
    sectorContrast ![1,0,1,0] = 1 ∧ sectorContrast ![1,0,-1,0] = -1 ∧
    sectorContrast ![1,0,Complex.I,0] = Complex.I := by
  norm_num [sectorContrast,sectorOverlap,density_sum_sq,Fin.sum_univ_four]

theorem sectorContrast_bound (v : Col) : ‖sectorContrast v‖ ≤ 1 := by
  by_cases h : waveCurrent v 0 = 0
  · simp [sectorContrast,h]
  have a : 0 < waveCurrent v 0 := lt_of_le_of_ne ((norm_nonneg _).trans
    (overlap_bound v)) (Ne.symm h)
  rw [sectorContrast,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a,
    div_le_iff₀ a,one_mul]
  exact overlap_bound v

theorem sectorContrast_diff {v : Col} (h : 0 < waveCurrent v 0) :
    DifferentiableAt ℝ sectorContrast v := by
  have a := sectorOverlap_smooth.differentiable (by decide) v
  have b := ((Complex.ofRealCLM.differentiableAt).comp v
    ((smooth_current 0).differentiable one_ne_zero v))
  have d : (Complex.ofRealCLM ∘ fun w => waveCurrent w 0) v ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h.ne'
  unfold sectorContrast
  simp only [div_eq_mul_inv]
  exact (a.const_mul (2:ℂ)).mul (b.inv d)

theorem sectorContrast_flip (v : Col) : sectorContrast (sectorFlip v) = sectorContrast v := by
  rw [sectorContrast,sectorContrast,flip_density,flip_overlap]

theorem sectorContrast_scale (hz : z ≠ 0) (v : Col) :
    sectorContrast (z • v) = sectorContrast v := by
  have c : sectorOverlap (z • v) = (star z * z) * sectorOverlap v := by
    simp only [sectorOverlap,Pi.smul_apply,smul_eq_mul,star_mul]
    ring
  rw [sectorContrast,sectorContrast,density_complex_scale,c,Complex.ofReal_mul,
    Complex.normSq_eq_norm_sq,complex_sq_eq,mul_left_comm (2:ℂ) (star z * z),
    mul_div_mul_left _ _ (mul_ne_zero (star_ne_zero.mpr hz) hz)]

theorem loss_contrast (m : ℝ) (u v : ℂ) (x : Spacetime) :
    sectorContrast (lossWave m u v x) =
      massTurn (2 * star u * v / ↑(‖u‖^2 + ‖v‖^2)) m (x 0) := by
  have a := Complex.ofReal_ne_zero.mpr (show (lossDen x)⁻¹ ^ 2 ≠ 0 from
    pow_ne_zero _ (inv_ne_zero (lossDen_pos _).ne'))
  rw [sectorContrast,loss_overlap,loss_density,Complex.real_smul,
    Complex.ofReal_mul (‖u‖^2 + ‖v‖^2),mul_left_comm,
    mul_comm (↑(‖u‖^2 + ‖v‖^2) : ℂ),mul_div_mul_left _ _ a,massTurn]
  ring

end Zitter.SelfField
