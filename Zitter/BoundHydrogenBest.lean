/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPContact

/-!
# The unique minimax static charge for hydrogen
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {M B δ : ℝ}

/-- Larger of the two absolute binding errors, in the units of M.
The experimental bindings are B and B-δ. -/
def bindingError (μ : Measure ℝ≥0) (M B δ : ℝ) : ℝ :=
  max |B - M * (1 - channelEnergy μ 1)| |M * (1 - channelEnergy μ (-2)) - (B - δ)|

theorem bindingError_le (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (p : 0 < z) (q : z < 1) (hm : 0 < M)
    (x : B - M * (1 - channelEnergy (singleShell z 0) 1) = r)
    (y : M * (1 - channelEnergy (singleShell z 0) (-2)) - (B - δ) = r) (hr : 0 ≤ r) :
    r ≤ bindingError μ M B δ ∧ (bindingError μ M B δ = r ↔ μ = singleShell z 0) := by
  have a : bindingError μ M B δ ≤ r → μ = singleShell z 0 := by
    intro b
    obtain ⟨s,t⟩ := max_le_iff.mp b
    refine p_contact hz hu p q ?_ ?_
    · apply le_of_mul_le_mul_left _ hm
      linarith only [x,(abs_le.mp s).2]
    apply le_of_mul_le_mul_left _ hm
    linarith only [y,(abs_le.mp t).2]
  have t : bindingError (singleShell z 0) M B δ = r := by
    rw [bindingError,x,y,abs_of_nonneg hr,max_self]
  refine ⟨?_,fun b => a b.le,by rintro rfl; exact t⟩
  rcases le_total r (bindingError μ M B δ) with l|l
  · exact l
  rw [a l,t]

/-- Among *all* positive spherical subcritical sources, the unique
minimax fit is a point. Its two signed binding errors are equal and
opposite. No charge, radius, density ansatz or radial state is supplied. -/
theorem hydrogen_minimax (hm : 123491000000000 ≤ M)
    (hb : B ≤ 822026510) (hd : 10968.83 ≤ δ) (hi : δ < B) :
    ∃ z ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 12.538 < r ∧
      (123558996000000 ≤ M → 15.549 < r) ∧
      B - M * (1 - channelEnergy (singleShell z 0) 1) = r ∧
      M * (1 - channelEnergy (singleShell z 0) (-2)) - (B - δ) = r ∧
      ∀ μ : Measure ℝ≥0, ∀ [IsFiniteMeasure μ], 0 < μ.real univ → μ.real univ < 1 →
        r ≤ bindingError μ M B δ ∧ (bindingError μ M B δ = r ↔ μ = singleShell z 0) := by
  have p : 0 < M := by linarith only [hm]
  have j : (2 * B - δ) / M ∈ Ioo (0 : ℝ) 0.1 := by
    rw [mem_Ioo,lt_div_iff₀ p,div_lt_iff₀ p]
    exact ⟨by linarith only [hd,hi],by linarith only [hm,hb,hd]⟩
  have g : √((1 : ℝ) / 2) < 0.8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have f : √((3 : ℝ) / 4) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨z,⟨a,b⟩,w⟩ := p_balance (S := 2 - (2 * B - δ) / M)
    ⟨by linarith only [j.2,g,f],by linarith only [j.1]⟩
  let ν := singleShell z 0
  let r := B - M * (1 - channelEnergy ν 1)
  have y : M * (1 - channelEnergy ν (-2)) - (B - δ) = r := by
    have t := congrArg (fun v => M * v) w
    rw [mul_sub,mul_div_cancel₀ _ p.ne'] at t
    unfold r ν
    linarith only [t]
  have i : ν.real univ = z := single_total a.le _
  have l : 0 < ν.real univ := by rwa [i]
  have u : ν.real univ < 1 := by rwa [i]
  have h₁ := angular_minimum 0 true l u
  have h₂ := angular_minimum 1 false l u
  simp only [signedMass, Bool.false_eq_true, ite_false,ite_true,neg_neg,Nat.cast_one,
    Nat.cast_zero,zero_add,show (1 : ℝ) + 1 = 2 by norm_num] at h₁ h₂
  have h := hydrogen_level_error l u hm hb hd h₁ h₂
  rw [y] at h
  have o : 12.538 < r := h.1.elim id id
  exact ⟨z,⟨a,b⟩,r,o,fun m => (h.2 m).elim id id,rfl,y,
    fun _ _ hz hu => bindingError_le hz hu a b p rfl y (by linarith only [o])⟩

end Zitter.BoundElectron
