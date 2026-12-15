/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SpinFrame

/-!
# The Pauli equations in the moving spin frame

The two spatial Pauli equations are exactly the upper and lower
parts of the zero spatial Dirac action. Conjugating the spin in
direction N by the frame diagonalizes the curvature term.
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

private abbrev X : M := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]

theorem spatial_pauli_iff (q : ℝ) (a : Pot) (ψ : Spinor) (x : Spacetime) :
    spatialAction q a ψ x = 0 ↔
      ∑ i : Fin 3, (blockSpin i).mulVec (kineticColumn q a ψ i.succ x) = 0 := by
  have h (i : Fin 3) : X * currentMatrix i.succ = -blockSpin i := by
    rw [current_entries]
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [X, A, standardCoeffs, blockSpin, Matrix.mul_apply, Fin.sum_univ_four]
  have xx : X * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_four]
  have e (u : Col) : u = 0 ↔ X.mulVec u = 0 := by
    constructor
    · rintro rfl
      exact Matrix.mulVec_zero _
    intro b
    have k := congrArg X.mulVec b
    rwa [Matrix.mulVec_mulVec, xx, Matrix.one_mulVec, Matrix.mulVec_zero] at k
  rw [e (spatialAction q a ψ x)]
  simp only [spatialAction, Matrix.mulVec_neg, Matrix.mulVec_sum, Matrix.mulVec_mulVec,
    h, Matrix.neg_mulVec, Finset.sum_neg_distrib, neg_neg]

set_option maxHeartbeats 1600000 in
-- The two diagonal blocks give sixteen complex polynomial equations.
/-- The two spin eigenspaces for N become constant in this frame. -/
theorem frame_direction (x : Spacetime) :
    spinFrame x * (∑ i : Fin 3, lossAxis x i.succ • blockSpin i) =
      lossDen x • (blockSpin 2 * spinFrame x) := by
  ext j k
  fin_cases j <;> fin_cases k <;> apply Complex.ext <;>
    simp [Fin.sum_univ_three, lossAxis, lossDen, spinFrame, blockSpin, Matrix.mul_apply,
      Fin.sum_univ_four, sq, Complex.mul_re, Complex.mul_im] <;> ring

theorem frame_contraction (x : Spacetime) :
    (∑ i : Fin 3, blockSpin i * spinFrame (-x) * blockSpin i) = (2 : ℝ) • (1 : M) +
      spinFrame x := by
  ext j k
  fin_cases j <;> fin_cases k <;> apply Complex.ext <;>
    simp [Fin.sum_univ_three, spinFrame, blockSpin, Matrix.mul_apply, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem spinFrame_entry_smooth {n : WithTop ℕ∞} (i j : Fin 4) :
    ContDiff ℝ n (fun z : Spacetime => spinFrame z i j) := by
  have c (i : Fin 4) : ContDiff ℝ n (fun z : Spacetime => (z i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) i)
  have v (k : Fin 4) : ContDiff ℝ n (fun z : Spacetime => Complex.I * (z k : ℂ)) :=
    contDiff_const.mul (c k)
  have o : ContDiff ℝ n (fun _ : Spacetime => (1:ℂ)) := contDiff_const
  have z : ContDiff ℝ n (fun _ : Spacetime => (0:ℂ)) := contDiff_const
  fin_cases i <;> fin_cases j <;> first
    | exact z
    | exact o.sub (v 3)
    | exact o.add (v 3)
    | exact (v 1).neg.sub (c 2)
    | exact (v 1).neg.add (c 2)

theorem frame_spatial_smooth {n : WithTop ℕ∞} (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n (fun z => (spinFrame z).mulVec (ψ z)) := by
  have v (i : Fin 4) : ContDiff ℝ n (fun z => ψ z i) := contDiff_pi.mp hψ i
  apply contDiff_pi.mpr
  intro i
  exact ContDiff.sum (s := Finset.univ) (f := fun j z => spinFrame z i j * ψ z j)
    (fun j _ => (spinFrame_entry_smooth i j).mul (v j))

end Zitter.SelfField
