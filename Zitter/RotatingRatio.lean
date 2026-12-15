/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ProjectiveRoots

/-!
# The moving equation on the projective line

Along a track the ratio of two homogeneous forms is a
rotating nonzero complex number. Sampling once per turn
fixes a nonzero polynomial and leaves at most k distinct
field lines, including the possible root at infinity.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

open Polynomial
variable {k n : ℕ} {p p' : Polynomial ℂ} {x y : Spacetime} {z ε : ℂ}
variable {γ δ : ℝ → Spacetime} {m r s u t T : ℝ}

theorem hopfPair_track_phase (path : NullTrack (hopfPair k p p' m) γ) :
    (∀ t, hopfForm k p (γ t) ≠ 0) ∧
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ t,
      hopfForm k p' (γ t) / hopfForm k p (γ t) = ε * helixPhase (-(2*m)) t := by
  let U := fun t => hopfForm k p (γ t)
  let W := fun t => hopfForm k p' (γ t)
  have h (t) : U t ≠ 0 ∧
      (W t * helixPhase (2*m) t = U t ∨ W t * helixPhase (2*m) t = -U t) := by
    have w := (path.2 t).2
    have e := lossWave_NullAt m (U t) (W t) (γ t)
    rw [(path.2 t).1] at e
    unfold NullAt at w e
    simp only [hopfPair] at w
    unfold U W
    simp only [U,W,massTurn] at e
    exact e.mp w
  have a : Continuous U := (hopfForm_smooth k p).continuous.comp path.1.continuous
  have b : Continuous W := (hopfForm_smooth k p').continuous.comp path.1.continuous
  have n : Continuous (helixPhase (2*m)) := continuous_iff_continuousAt.mpr fun t =>
    (helixPhase_deriv _ t).continuousAt
  have y : Continuous (fun t => W t * helixPhase (2*m) t / U t) :=
    (b.mul n).div a (fun t => (h t).1)
  obtain ⟨ε,pε,e⟩ := continuous_unit_sign y (fun t => by
    simpa only [div_eq_iff (h t).1,one_mul,neg_one_mul] using (h t).2)
  refine ⟨fun t => (h t).1,ε,pε,fun t => ?_⟩
  change W t / U t = _
  rw [helixPhase_neg,← div_eq_mul_inv,div_eq_div_iff (h t).1 (helixPhase_ne _ _)]
  exact (div_eq_iff (h t).1).mp (e t)

theorem rotating_ratio_deriv (hm : m ≠ 0) (he : ε ≠ 0) (s : ℝ) :
    ∃ z : ℂ, z ≠ 0 ∧ HasDerivAt (fun t => ε * helixPhase (-(2*m)) t) z s := by
  refine ⟨_,?_,(helixPhase_deriv _ _).const_mul ε⟩
  exact mul_ne_zero he (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hm))) Complex.I_ne_zero) (helixPhase_ne _ _))

theorem rotating_ratio_period (hm : m ≠ 0) (ε : ℂ) :
    Function.Periodic (fun t => ε * helixPhase (-(2*m)) t) (π / m) := by
  intro t
  dsimp only
  rw [helixPhase_neg,helixPhase_neg,show π / m = 2 * π / (2 * m) by field_simp,
    helixPhase_period (mul_ne_zero two_ne_zero hm)]

theorem rotating_ratio_labels (hp : p.natDegree ≤ k) (hq : p'.natDegree ≤ k)
    (hm : m ≠ 0) (he : ε ≠ 0) (nz : ∀ t, hopfForm k p (γ t) ≠ 0)
    (rel : ∀ t, hopfForm k p' (γ t) / hopfForm k p (γ t) =
      ε * helixPhase (-(2 * m)) t) (s : ℝ) :
    ∃ S : Finset (Option ℂ), S.card ≤ k ∧
      ∀ n : ℕ, hopfLabel (γ (s + n * (π / m))) ∈ S := by
  let f := fun t => ε * helixPhase (-(2*m)) t
  let P := p' - C (f s) * p
  have h (t) : hopfForm k P (γ t) = 0 ↔ f t = f s := by
    unfold P
    rw [hopfForm_sub,hopfForm_scale,sub_eq_zero,← div_eq_iff (nz t),rel]
  have d : P.natDegree ≤ k := (natDegree_sub_le _ _).trans
    (max_le hq ((natDegree_C_mul_le _ _).trans hp))
  have a : P ≠ 0 := by
    intro e
    have eq : f = fun _ => f s := by
      funext t
      exact (h t).mp (by simp [e,hopfForm])
    obtain ⟨z,y,w⟩ := rotating_ratio_deriv hm he s
    change HasDerivAt f z s at w
    rw [eq] at w
    exact y (w.unique (hasDerivAt_const s (f s)))
  obtain ⟨S,count,v⟩ := hopfForm_labels d a
  exact ⟨S,count,fun n => v _ ((h _).mpr ((rotating_ratio_period hm ε).nat_mul n s))⟩

end Zitter.SelfField
