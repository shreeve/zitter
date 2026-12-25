/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseLift

/-!
# Nodeless states in all Dirac angular channels
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

theorem phase_pair (l : -(π / 2) < x) (u : x ≤ π / 4) :
    0 < cos x ∧ sin x ≤ cos x := by
  refine ⟨cos_pos_of_mem_Ioo ⟨l, by linarith [pi_pos]⟩, ?_⟩
  have y := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr u)
    (show π / 4 - x ≤ π by linarith [pi_pos])
  rw [sin_sub, sin_pi_div_four, cos_pi_div_four] at y
  exact le_of_mul_le_mul_left (sub_nonneg.mp y) (by positivity)

/-- The construction also applies when a point is partially screened,
as long as a positive Coulomb tail remains. -/
theorem PhaseSource.channel (v : PhaseSource k V)
    (hk : k ≤ -1 ∨ 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (g : ContinuousOn V (Ioi 0))
    (t : ∃ y : ℝ, 0 < y ∧ ∀ x, 1 ≤ x → y ≤ effective V x) :
    ∃ E ∈ Ico (0 : ℝ) 1, ∃ P Q : ℝ → ℝ, Channel k 1 E V P Q ∧ Regular P Q ∧
      ∀ r, 0 < r → 0 < P r ∧ Q r ≤ P r ∧ (k < 0 → 0 ≤ Q r) := by
  obtain ⟨c, R, p, u, q, l⟩ := phase_cut hk hu
  obtain ⟨E, he, F, d, h⟩ := phase_match hk hz hu v w g t l p
  have i := phase_left hk p u q d (fun r hr t => ⟨(h r hr).1.1, (h r hr).2.2 t⟩)
  have j := phase_right hz he.2 w d (fun _ hr => (h _ hr).2.1) (fun _ hr => (h _ hr).1.2)
  let P := fun r => exp (logLength k F r) * cos (F r)
  let Q := fun r => exp (logLength k F r) * sin (F r)
  have b (r : ℝ) (hr : 0 < r) : 0 < P r ∧ Q r ≤ P r ∧ (k < 0 → 0 ≤ Q r) := by
    have y := (h _ hr).1
    have g := phase_pair (phase_open v he.1 d (fun _ t => (h _ t).1.1) hr) y.2
    refine ⟨mul_pos (exp_pos _) g.1, mul_le_mul_of_nonneg_left g.2 (exp_pos _).le, ?_⟩
    intro z
    have a : 0 ≤ F r := by simpa [startAngle, z] using y.1
    exact mul_nonneg (exp_pos _).le (sin_nonneg_of_nonneg_of_le_pi a
      (by linarith [y.2, pi_pos]))
  refine ⟨E, he, P, Q, phase_lift hk d, ⟨?_, ?_, ?_, ?_, 1, one_pos,
    Or.inl (b 1 one_pos).1.ne'⟩, b⟩
  · exact length_lim i (fun _ => abs_cos_le_one _)
  · exact length_lim i (fun _ => abs_sin_le_one _)
  · exact length_lim j (fun _ => abs_cos_le_one _)
  exact length_lim j (fun _ => abs_sin_le_one _)

/-- A discrete regular solution for each index, with nonzero upper
component everywhere on the open ray. There is no assumed solution in
the input, and no assumption of finite nuclear size. -/
theorem channel_exists (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hk : k ≤ -1 ∨ 1 ≤ k) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    ∃ E ∈ Ico (0 : ℝ) 1, ∃ P Q : ℝ → ℝ, Channel k 1 E (shells μ) P Q ∧ Regular P Q ∧
      ∀ r, 0 < r → 0 < P r ∧ Q r ≤ P r ∧ (k < 0 → 0 ≤ Q r) := by
  have v := spherical_source μ
  exact (v.1.phase k).channel hk hz hu (shells_above_point μ) (potential_continuous v.2)
    ⟨_, positive_charge μ hz,fun _ hx => v.1.charge (mem_Ioi.mpr one_pos) (one_pos.trans_le hx) hx⟩

end Zitter.BoundElectron
