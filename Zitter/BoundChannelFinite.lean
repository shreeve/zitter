/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelNorm

/-!
# Finiteness of the Coulomb integral without a prescribed power at the origin
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

variable {m : ℝ} {A D : ℝ → ℝ}

theorem Channel.balance_step (h : Channel k m E V P Q) (hr : 0 < r) :
    HasDerivAt (balance P Q)
      (-2 * k * (density P Q r / r) - 2 * (E - V r) * flow P Q r) r := by
  refine (((h.upper _ hr).pow 2).sub ((h.lower _ hr).pow 2)).congr_deriv ?_
  simp only [density, flow, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem Channel.coulomb (h : Channel k m E V P Q) (b : Regular P Q)
    (hz : 0 < z) (hu : z < 1) (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (i : IntegrableOn (density P Q) (Ioi 0)) :
    IntegrableOn (fun r => density P Q r / r) (Ioi 0) := by
  obtain ⟨c, j, y⟩ : ∃ c : ℝ, |c| = 1 ∧ 1 ≤ c * k := by
    rcases h.index with u|u
    · exact ⟨-1, by norm_num, by linarith⟩
    exact ⟨1, by norm_num, by linarith⟩
  let F := fun x => c * balance P Q x
  let A := fun x => 2 * |E| * density P Q x
  let B := fun x => A x + c * (2 * k * (density P Q x / x) + 2 * (E - V x) * flow P Q x)
  have e (x : ℝ) (hx : 0 < x) : 2 * (1 - z) * (density P Q x / x) ≤ B x := by
    have d := potential_absolute hx le_rfl hz (w x hx)
    have t := mul_le_mul ((abs_sub E (V x)).trans (add_le_add le_rfl d))
      (flow_abs P Q x) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at t
    have l : |c * ((E - V x) * flow P Q x)| ≤ (|E| + z / x) * density P Q x := by
      rw [abs_mul, j, one_mul]
      exact t
    have p : 0 ≤ density P Q x / x := by unfold density; positivity
    unfold B A
    simp only [div_eq_mul_inv] at p l ⊢
    linarith only [(abs_le.mp l).1, mul_le_mul_of_nonneg_right y p]
  have t : 0 < 2 * (1 - z) := by linarith
  have n : ContinuousOn (density P Q) (Ioi 0) :=
    fun _ hx => (h.density_step hx).continuousAt.continuousWithinAt
  have l {L : Filter ℝ} (u : Tendsto P L (𝓝 0)) (v : Tendsto Q L (𝓝 0)) :
      Tendsto F L (𝓝 0) := by
    simpa only [F, balance, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero] using!
      ((u.pow 2).sub (v.pow 2)).const_mul c
  have g : IntegrableOn B (Ioi 0) := by
    refine (ray_partition (A := A) (B := B) (l b.leftP b.leftQ) (l b.rightP b.rightQ)
      (i.integrable.const_mul _) (continuousOn_const.mul n) ?_ ?_).1
    · intro x hx
      exact (mul_nonneg t.le (by unfold density; positivity)).trans (e _ hx)
    intro x hx
    refine ((h.balance_step hx).const_mul c).congr_deriv ?_
    unfold B
    ring
  apply (g.integrable.div_const (2 * (1 - z))).mono'
    ((n.div continuousOn_id (fun _ hx => (mem_Ioi.mp hx).ne')).aestronglyMeasurable
      measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  change ‖density P Q x / x‖ ≤ _
  rw [Real.norm_of_nonneg (show 0 ≤ density P Q x / x by unfold density; positivity)]
  exact (le_div_iff₀' t).mpr (e x hx)

/-- In the mass gap, regular boundary conditions are equivalent to finite
norm, finite Coulomb integral and a nonzero state. -/
theorem Channel.finite_iff (h : Channel k m E V P Q)
    (hz : 0 < z) (hu : z < 1) (he : |E| < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) :
    Regular P Q ↔ IntegrableOn (density P Q) (Ioi 0) ∧
      IntegrableOn (fun r => density P Q r / r) (Ioi 0) ∧ 0 < weight P Q := by
  refine ⟨fun b => ?_, fun i => h.regularity i.1 i.2.1 i.2.2⟩
  obtain ⟨p, q⟩ := h.normal b hz he w
  exact ⟨p, h.coulomb b hz hu w p, q⟩

end Zitter.BoundElectron
