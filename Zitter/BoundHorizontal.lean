/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundStretched

/-!
# Reading both amplitudes on the positive horizontal ray
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

theorem horizontal_pole (flip : Bool) (r : ℝ) :
    slash (r • axis 0) (pole flip) =
      if flip then ![0,-(r : ℂ),0,0] else ![0,0,0,-(r : ℂ)] := by
  cases flip <;> funext i <;> fin_cases i <;>
    simp [pole,slash,axis_coord,A,standardCoeffs,Fin.sum_univ_three,spinUp]

theorem stretched_amplitudes (l : ℕ) (flip : Bool) (P Q : ℝ → ℝ) (hr : 0 < r) :
    P r = r * (stretched l flip P Q (r • axis 0) (if flip then 2 else 0)).re ∧
    Q r = -r * (stretched l flip P Q (r • axis 0) (if flip then 1 else 3)).im := by
  rw [stretched,winding_horizontal l hr,one_smul,spinor,horizontal_norm hr,horizontal_pole]
  cases flip <;> simp [largeWave,lowerWave,pole,spinUp,-Complex.ofReal_div] <;>
    constructor <;> field_simp

theorem pole_independent (flip : Bool) (hr : 0 < r)
    (h : p • pole flip - q • (Complex.I • slash (r • axis 0) (pole flip)) = 0) :
    p = 0 ∧ q = 0 := by
  rw [horizontal_pole] at h
  have i := congrArg (fun u : Column => (u (if flip then 2 else 0)).re) h
  have j := congrArg (fun u : Column => (u (if flip then 1 else 3)).im) h
  cases flip <;> simpa [pole,spinUp,hr.ne'] using And.intro i j

theorem Eigen.stretched_diff {flip : Bool} (h : Eigen m E V (stretched l flip P Q)) (hr : 0 < r) :
    DifferentiableAt ℝ P r ∧ DifferentiableAt ℝ Q r := by
  obtain ⟨D, hd, _⟩ := h (r • axis 0) (by rw [horizontal_norm hr]; exact hr)
  have d (i : Fin 4) :
      DifferentiableAt ℝ (fun t : ℝ => stretched l flip P Q (t • axis 0) i) r := by
    have t := (hasDerivAt_pi.mp (hd 0) i).scomp_of_eq r
      ((hasDerivAt_id' r).sub_const r) (sub_self r).symm
    simpa only [Function.comp_def, ← add_smul, add_sub_cancel] using t.differentiableAt
  constructor
  · refine (differentiableAt_id.mul
      (Complex.reCLM.differentiableAt.comp r (d (if flip then 2 else 0)))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with t ht
    exact (stretched_amplitudes l flip P Q ht).1
  · refine (differentiableAt_id.neg.mul
      (Complex.imCLM.differentiableAt.comp r (d (if flip then 1 else 3)))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with t ht
    exact (stretched_amplitudes l flip P Q ht).2

end Zitter.BoundElectron
