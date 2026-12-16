/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalRotation

/-!
# Uniform growth of the magnetic numerator

Rescale the loop variable and both fermion numerators together. This
expresses the quotient by (1+‖l‖)² on a compact parameter set, without
postulating any high-momentum behavior of the numerator.
-/

noncomputable section
namespace Zitter.Causal
open MeasureTheory Vertex Metric Set
open scoped Matrix.Norms.Elementwise

variable {n : ℕ}

private def scaled (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime)
    (u : Param) (s : ℝ) (l : FourSpace) :=
  2 * (u.2 : ℂ) * project G m p k (fun i =>
    contract G ((s • fermion G m (k-translation p k u) - wickSlash G l) * G i *
      (s • fermion G m (p-translation p k u) - wickSlash G l)))

private theorem scaled_cont (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) :
    Continuous (fun a : Param × ℝ × FourSpace => scaled G m p k a.1 a.2.1 a.2.2) := by
  have hp := (project G m p k).continuous_of_finiteDimensional
  have hc := (contract G).continuous_of_finiteDimensional
  unfold scaled
  apply Continuous.mul (by fun_prop)
  apply hp.comp
  apply continuous_pi
  intro i
  apply hc.comp
  simp only [fermion, slash, wickSlash, Pi.sub_apply]
  fun_prop

theorem wickNum_cont (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) :
    Continuous (Function.uncurry (wickNum G m p k)) := by
  have h := (scaled_cont G m p k).comp
    (show Continuous (fun a : Param × FourSpace => (a.1, (1 : ℝ), a.2)) by fun_prop)
  unfold Function.uncurry wickNum wickTriangle
  simpa only [Function.comp_def, scaled, one_smul] using h

private theorem rescale (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime)
    (u : Param) (s : ℝ) (l : FourSpace) :
    scaled G m p k u s (s • l) = s^2 • wickNum G m p k u l := by
  have e : wickSlash G (s • l) = s • wickSlash G l := by
    simp only [wickSlash, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  have t : (fun i => contract G ((s • fermion G m (k-translation p k u) - wickSlash G (s • l)) *
        G i * (s • fermion G m (p-translation p k u) - wickSlash G (s • l)))) =
      s^2 • wickTriangle G m p k (translation p k u) l := by
    funext i
    rw [e, ← smul_sub, ← smul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, map_smul, sq, Pi.smul_apply]
    rfl
  rw [scaled, t, wickNum, ← Complex.coe_smul, map_smul, ← Complex.coe_smul, mul_smul_comm]

/-- A quadratic envelope, independent of both Feynman parameters. -/
theorem numerator_growth (G : Fin 4 → SpinMatrix n) (m : ℝ) (p k : Spacetime) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ square, ∀ l : FourSpace,
      ‖wickNum G m p k u l‖ ≤ K * (1 + ‖l‖^2) := by
  obtain ⟨C,hC⟩ := (compact_square.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : FourSpace) 1))).exists_bound_of_continuousOn
      (scaled_cont G m p k).continuousOn
  refine ⟨2*|C|, by positivity, ?_⟩
  intro u hu l
  let s := (1+‖l‖)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have x : s • l ∈ closedBall (0 : FourSpace) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le,
      show s = (1+‖l‖)⁻¹ from rfl, inv_mul_le_iff₀]
    · linarith
    · positivity
  have j := (hC (u,s,s • l) ⟨hu,⟨hs.le,hs1⟩,x⟩).trans (le_abs_self C)
  dsimp only at j
  rw [rescale, norm_smul, Real.norm_of_nonneg (sq_nonneg _), show s = (1+‖l‖)⁻¹ from rfl,
    inv_pow, inv_mul_le_iff₀ (by positivity)] at j
  apply j.trans
  rw [mul_comm _ |C|, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖l‖-1)]) (abs_nonneg C)

end Zitter.Causal
