/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySource

/-!
# A phase regular at the origin, before imposing decay at infinity
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

def large (k : ℝ) (F : ℝ → ℝ) (r : ℝ) := exp (logLength k F r) * cos (F r)
def small (k : ℝ) (F : ℝ → ℝ) (r : ℝ) := exp (logLength k F r) * sin (F r)

/-- A normalized shot from the distinguished sector at r=0. -/
structure Shot (k e : ℝ) (V F : ℝ → ℝ) : Prop where
  index : k ≤ -1 ∨ 1 ≤ k
  step : ∀ r, 0 < r → HasDerivAt F (phaseField k e V r (F r)) r
  origin : ∃ c, 0 < c ∧ c < π / 4 ∧ ∀ᶠ r in 𝓝[>] 0, |F r - startAngle k| ≤ c

theorem Shot.channel (h : Shot k e V F) :
    Channel k 1 e V (large k F) (small k F) := phase_lift h.index h.step

theorem Shot.cont (h : Shot k e V F) : ContinuousOn F (Ioi 0) :=
  fun _ hr => (h.step _ hr).continuousAt.continuousWithinAt

theorem Shot.left (h : Shot k e V F) : Tendsto (logLength k F) (𝓝[>] 0) atBot := by
  obtain ⟨c,hc,c₁,p⟩ := h.origin
  obtain ⟨R,u,l⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp p
  have y : 0 < cos (2*c) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have a : 1 ≤ |k| := by rw [le_abs]; rcases h.index with i|i <;> grind
  apply log_left (mul_pos (zero_lt_one.trans_le a) y) u (fun _ hr => length_step h.step hr)
  intro x hx t
  have i : |F x - startAngle k| ≤ c := l ⟨hx,t⟩
  have s := (start_turn k (F x - startAngle k)).2
  rw [add_sub_cancel] at s
  have j := cos_le_cos_of_nonneg_of_le_pi
    (abs_nonneg (2 * (F x - startAngle k))) (show 2 * c ≤ π by linarith [pi_pos])
    (by rw [abs_mul,abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left i two_pos.le)
  rw [cos_abs] at j
  rw [lengthSlope,s]
  exact sub_le_sub (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left j (abs_nonneg _)) hx.le) (sin_le_one _)

theorem Shot.leftP (h : Shot k e V F) : Tendsto (large k F) (𝓝[>] 0) (𝓝 0) :=
  length_lim h.left (fun _ => abs_cos_le_one _)

theorem Shot.leftQ (h : Shot k e V F) : Tendsto (small k F) (𝓝[>] 0) (𝓝 0) :=
  length_lim h.left (fun _ => abs_sin_le_one _)

theorem shot_live (k : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    large k F r ≠ 0 ∨ small k F r ≠ 0 := by
  by_contra! t
  have i := (mul_eq_zero.mp t.1).resolve_left (exp_pos _).ne'
  have j := (mul_eq_zero.mp t.2).resolve_left (exp_pos _).ne'
  have d := sin_sq_add_cos_sq (F r)
  simp [i,j] at d

theorem Shot.regular (h : Shot k e V F) (t : Tendsto (logLength k F) atTop atBot) :
    Regular (large k F) (small k F) :=
  ⟨h.leftP,h.leftQ,length_lim t (fun _ => abs_cos_le_one _),
    length_lim t (fun _ => abs_sin_le_one _),1,one_pos,shot_live _ _ _⟩

theorem zero_not_shot (e : ℝ) (V F : ℝ → ℝ) : ¬ Shot 0 e V F :=
  fun h => no_zero_channel h.channel

end Zitter.BoundElectron.Parity
