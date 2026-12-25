/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertTrace

/-!
# Counting half turns with rational cross sections
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


/-- On [a,infinity), a smooth angle beginning in the right
half-plane and ending on the n-th branch at X. -/
def Turns (P Q : ℝ → ℝ) (z a X : ℝ) (n : ℕ) : Prop :=
  0 < P a ∧ a ≤ X ∧ P X ≠ 0 ∧ ∃ H,
    H =ᶠ[𝓝 a] localAngle P Q z ∧
    H X = arctan (z * Q X / P X) + n * π ∧
    ∀ x, a ≤ x → PhaseTrace P Q H z x

theorem zero_turns (h : a ≤ X) (p : ∀ x, a ≤ x → 0 < P x) :
    Turns P Q z a X 0 :=
  ⟨p _ le_rfl,h,(p _ h).ne',localAngle P Q z,EventuallyEq.rfl,
    by rw [localAngle,chart_right (p _ h),Nat.cast_zero,zero_mul,add_zero],
    fun _ j => local_trace (.inl (p _ j).ne')⟩

theorem more_turns (p : 0 < z) (c : Continuous P) (i : a ≤ b) (j : b < t)
    (l : ∀ x ∈ Icc a b, 0 < P x) (u : ∀ x ∈ Icc b t, 0 < Q x)
    (h : Turns (-P) (-Q) z t X n) :
    Turns P Q z a X (n + 1) := by
  obtain ⟨ht,w,y,H,hf,hx,g⟩ := h
  have r := i.trans_lt j
  have s : P t < 0 := neg_pos.mp ht
  let J := fun x => if x < t then localAngle P Q z x else π + H x
  refine ⟨l a ⟨le_rfl,i⟩,r.le.trans w,(by simpa using y),J,?_,?_,?_⟩
  · filter_upwards [gt_mem_nhds r] with x v
    exact ite_eq_left v
  · unfold J
    rw [ite_eq_right w.not_gt,hx,Pi.neg_apply,Pi.neg_apply,mul_neg,neg_div_neg_eq,
      Nat.cast_add,Nat.cast_one]
    ring
  intro x e
  rcases lt_trichotomy x t with q|rfl|q
  · have a : P x ≠ 0 ∨ 0 < z * Q x := by
      rcases le_total x b with d|d
      · exact .inl (l x ⟨e,d⟩).ne'
      exact .inr (mul_pos p (u x ⟨d,q.le⟩))
    refine (local_trace a).congr ?_
    filter_upwards [gt_mem_nhds q] with v hv
    exact ite_eq_left hv
  · refine (g _ le_rfl).advance.congr ?_
    filter_upwards [hf,c.continuousAt.eventually (gt_mem_nhds s)] with v hv a
    unfold J
    split
    · rw [hv,local_jump a]
    rfl
  refine (g x q.le).advance.congr ?_
  filter_upwards [lt_mem_nhds q] with v hv
  exact ite_eq_right (not_lt.mpr hv.le)

end Zitter.BoundElectron.Parity
