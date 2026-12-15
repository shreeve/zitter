/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SectorContrast

/-!
# Reading a lightlike current from the local overlap

For the finite Hopf family, lightlike current at positive
density is equivalent to normalized overlap ±1. General
spinors have fewer restrictions, as the crossed pair shows.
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

theorem contrast_extreme (v : Col) :
    (sectorContrast v).re^2 = 1 ↔ sectorContrast v = 1 ∨ sectorContrast v = -1 := by
  constructor
  · intro h
    have b := sectorContrast_bound v
    have q := Complex.normSq_eq_norm_sq (sectorContrast v)
    rw [Complex.normSq_apply] at q
    have c : (sectorContrast v).im = 0 := by
      nlinarith [norm_nonneg (sectorContrast v)]
    rcases sq_eq_one_iff.mp h with r|r
    · left
      exact Complex.ext r c
    right
    exact Complex.ext (by simpa using r) (by simpa using c)
  rintro (a|a) <;> simp [a]

theorem loss_contrast_light (m : ℝ) (u v : ℂ) (x : Spacetime)
    (pos : 0 < waveCurrent (lossWave m u v x) 0) :
    NullAt (lossWave m u v) x ↔
      sectorContrast (lossWave m u v x) = 1 ∨ sectorContrast (lossWave m u v x) = -1 := by
  have a := pos
  rw [loss_density] at a
  have k := (pos_of_mul_pos_left a (by positivity)).ne'
  rw [NullAt,and_iff_right pos,hopf_rate_null_iff pos.ne' (lossWave_rate k m x),
    ← contrast_extreme,loss_contrast]
  simp only [massTurn,neg_mul,neg_div,Complex.neg_re,neg_sq]

theorem contrast_crossed :
    NullAt (fun _ => ![1,0,0,1]) 0 ∧ sectorContrast ![1,0,0,1] = 0 := by
  refine ⟨⟨?_,?_⟩,sectorContrast_examples.2.1⟩
  · norm_num [density_sum_sq,Fin.sum_univ_four]
  norm_num [current_square,scalarDensity,CorrelationCircle.B,standardCoeffs,Matrix.mulVec,
    dotProduct,
    Fin.sum_univ_four]

end Zitter.SelfField
