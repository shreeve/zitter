/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DiracInverse

/-!
# How much of a change in mass can a real potential absorb?

Fix the spinor at one event. Minimize the squared norm of the
change in its Dirac equation over the four real potential terms.
This quantifies the distinction between an exact singular reading
and a badly conditioned regular one.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}

private theorem frame_energy (u : Col) (r : ℝ) (c : Spacetime) :
    waveCurrent u 0 * waveCurrent (r • u + massFrame c u) 0 =
      r ^ 2 * (Q (waveCurrent u) - scalarDensity u ^ 2) +
        ∑ i, (r * massMoments u i + c i * waveCurrent u 0) ^ 2 := by
  let v := r • u + massFrame c u
  obtain ⟨e, f⟩ := massFrame_expansion u r c
  change waveCurrent u 0 * waveCurrent v 0 = _
  rw [← columnPair_self v, show columnPair v v = _ from columnPair_add _ _ v,
    columnPair_smul, columnPair_swap u, massFrame_pair]
  simp only [fun i => columnPair_swap ((standardCoeffs i).mulVec u) v]
  unfold v
  rw [e, ← massMoments_gap]
  simp only [f, mul_add, mul_sub, Finset.mul_sum]
  rw [add_assoc, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact squared error for a candidate mass shift d and effective
potential shift w. No denominator occurs. -/
theorem columnSource_error (u : Col) (d : ℝ) (w : Spacetime) :
    let J := waveCurrent u
    let σ := scalarDensity u
    J 0 * waveCurrent (columnSource d w u) 0 =
      (w 0) ^ 2 * (Q J - σ ^ 2) + (w 0 * σ + d * J 0) ^ 2 +
      ∑ i : Fin 3, (w 0 * J i.succ - w i.succ * J 0) ^ 2 := by
  dsimp only
  rw [columnSource, frame_energy, Fin.sum_univ_succ, ← add_assoc]
  simp only [Fin.cons_zero, Fin.cons_succ, massMoments_zero, massMoments_succ,
    neg_mul, sub_eq_add_neg]

/-- If the scalar vanishes, the optimal potential correction is
zero. At a flash this remains true although the correction is no
longer unique. -/
theorem mass_error_scalar_zero (u : Col) (h : scalarDensity u = 0) (d : ℝ) :
    IsLeast (range (fun w : Spacetime => waveCurrent (columnSource d w u) 0))
      (d ^ 2 * waveCurrent u 0) := by
  constructor
  · refine ⟨0, ?_⟩
    have e : columnSource d 0 u = d • β₀.mulVec u := by simp [columnSource_expand]
    dsimp only
    rw [e, current_smul, Pi.smul_apply, smul_eq_mul, beta_density]
  rintro _ ⟨w, rfl⟩
  have j : 0 ≤ Q (waveCurrent u) := by rw [current_square]; positivity
  by_cases z : waveCurrent u 0 = 0
  · rw [z, mul_zero]
    exact density_nonneg _
  apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (density_nonneg u) (Ne.symm z))).mp
  rw [columnSource_error]
  simp only [h, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, mul_pow, ← mul_assoc]
  rw [mul_comm (waveCurrent u 0), mul_assoc, ← sq]
  exact le_trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) j))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- After optimizing over all four potential components, the squared
residual at a timelike current is exactly d²ρ times a ratio of
invariants. The minimizing correction is −dσJ/Q(J). -/
theorem mass_error_timelike (u : Col) (h : 0 < Q (waveCurrent u)) (d : ℝ) :
    let J := waveCurrent u
    let σ := scalarDensity u
    IsLeast (range (fun w : Spacetime => waveCurrent (columnSource d w u) 0))
      (d ^ 2 * J 0 * ((Q J - σ ^ 2) / Q J)) := by
  intro J σ
  have j : 0 < Q J := h
  have p : 0 < J 0 := by
    apply lt_of_le_of_ne (density_nonneg u)
    intro z
    have e := density_zero z.symm
    rw [e] at h
    simp [waveCurrent, Q_apply] at h
  have complete (w : Spacetime) :
      J 0 * waveCurrent (columnSource d w u) 0 -
        J 0 * (d ^ 2 * J 0 * ((Q J - σ ^ 2) / Q J)) =
      (w 0 * Q J + d * σ * J 0)^2 / Q J +
        ∑ i : Fin 3, (w 0 * J i.succ - w i.succ * J 0) ^ 2 := by
    rw [show J 0 * waveCurrent (columnSource d w u) 0 = _ from columnSource_error u d w,
      add_sub_right_comm]
    congr 1
    change w 0 ^ 2 * (Q J - σ ^ 2) + (w 0 * σ + d * J 0) ^ 2 - _ = _
    field_simp
    ring
  constructor
  · let w := (-(d * σ) / Q J) • J
    refine ⟨w, ?_⟩
    apply mul_left_cancel₀ p.ne'
    rw [← sub_eq_zero, complete]
    have a : w 0 * Q J + d * σ * J 0 = 0 := by
      simp only [w, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have b (i : Fin 3) : w 0 * J i.succ - w i.succ * J 0 = 0 := by
      simp only [w, Pi.smul_apply, smul_eq_mul]
      ring
    simp [a, b]
  rintro _ ⟨w, rfl⟩
  apply (mul_le_mul_iff_right₀ p).mp
  rw [← sub_nonneg, complete]
  exact add_nonneg (div_nonneg (sq_nonneg _) j.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Zitter.SelfField
