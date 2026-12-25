/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityMode

/-!
# Shooting trajectories with a prescribed number of turns
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {n : ℕ}

theorem finite_order (ha : 0 < a) (ar : a ≤ r)
    (f : ∀ x, 0 < x → HasDerivAt F (phaseField k e V x (F x)) x)
    (g : ∀ x, 0 < x → HasDerivAt G (phaseField k e V x (G x)) x)
    (p : F a ≤ G a) : F r ≤ G r := by
  have w := scalar_barrier (F := fun x => F x - G x) (K := 2 + 2 * |k| / a) ha ar
    (fun _ hx => (f _ hx).sub (g _ hx))
    (fun x hx => (abs_le.mp (phase_lip k e ha hx.1 V (F x) (G x))).2)
  exact sub_nonpos.mp (w.1 (sub_nonpos.mpr p))

/-- Controls all finite shooting trajectories that end at π/4
above a prescribed multiple of π. The interval next to zero does not depend on n. -/
theorem cutoff_bounds (n : ℕ) (ha : 0 < a) (ar : a ≤ r) (rb : r ≤ b)
    (he : E ∈ Icc 0 1) (v : PhaseSource k V)
    (w : Electric z V Z)
    (h : 2 * R + z ≤ |k| * sin (2 * c)) (hc : 0 < c) (cu : c < π / 4)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (i : F a = startAngle k + c) (j : F b = π / 4 + n * π) :
    F r ∈ Icc (startAngle k) (π / 4 + n * π) ∧
        (n * π ≤ F r ∨ 0 ≤ E - 1 - V r) ∧ (r ≤ R → F r ≤ startAngle k + c) := by
  have l := ha.trans_le ar
  have p : 0 ≤ (n : ℝ) * π := by positivity
  have y (u : E - 1 - V r ≤ 0) : n * π ≤ F r := by
    refine (phase_down l rb d ?_).2 (by rw [j]; linarith only [pi_pos])
    intro s hs
    rw [← zero_add ((n : ℝ) * π),shift_field,phaseField,mul_zero,cos_zero,sin_zero]
    linarith only [u,v.potential l (l.trans_le hs.1) hs.1]
  refine ⟨⟨?_,?_⟩,(le_total (E - 1 - V r) 0).imp_left y,?_⟩
  · obtain ⟨G,t,g⟩ := phase_global k E ha w.pos w.box w.cont (startAngle k)
    have o := finite_order ha ar g d (by rw [t,i]; linarith only [hc])
    exact (phase_lower ha ar he.1 v g t).elim (fun j => j.trans o)
      (fun u => (start_range k).2.trans (p.trans (y u.2)))
  · rcases le_total (phaseField k E V r (π / 4)) 0 with q|q
    · apply (phase_down ha ar d ?_).1
      · rw [i]
        linarith only [(start_range k).2,p,pi_pos,cu]
      intro x hx
      rw [shift_field]
      exact (v.upper he.1 (ha.trans_le hx.1) hx.2).1 q
    apply (phase_up l rb d ?_).2
    · exact j.le
    intro x hx
    rw [shift_field]
    exact (v.upper he.1 l hx.1).2 q
  intro t
  exact (phase_down ha ar d (fun x hx => phase_near he.2 (ha.trans_le hx.1)
    (hx.2.trans t) (w.box _ (ha.trans_le hx.1)).1 h)).1 i.le

/-- The upper trial energy can be strictly below one. -/
theorem Electric.shoot (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) (n : ℕ)
    (he : e ∈ Icc 0 1) (w : Shot k e V G)
    (q : ∀ M, ∃ x, M ≤ x ∧ π / 4 + n * π ≤ G x)
    (h : 2 * R + z ≤ |k| * sin (2 * c)) (hc : 0 < c) (cu : c < π / 4)
    (hR : 0 < R) (ha : 0 < a) (ab : a ≤ b) :
    ∃ E ∈ Icc (0 : ℝ) e, ∃ F : ℝ → ℝ,
      (∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r) ∧
      ∀ r ∈ Icc a b, F r ∈ Icc (startAngle k) (π / 4 + n * π) ∧
        (n * π ≤ F r ∨ 0 ≤ E - 1 - V r) ∧ (r ≤ R → F r ≤ startAngle k + c) := by
  let s := min a R
  have p : 0 < s := lt_min ha hR
  obtain ⟨f,i,d,t⟩ := phase_family k p v.pos v.box v.cont
  let x := startAngle k + c
  obtain ⟨B,u,j⟩ := q b
  have y : s ≤ B := (min_le_left _ _).trans (ab.trans u)
  let H := fun E => f (E,x) B
  have m : Continuous H := (t B (p.trans_le y)).comp (continuous_id.prodMk continuous_const)
  have z₀ : H 0 ≤ π / 4 := by
    have c₀ := (phase_down (F := f (0,x)) (k := k) (E := 0) (V := V)
      p y (d (0,x)) (fun r hr => phase_zero hk v.subcritical (p.trans_le hr.1)
        (v.box _ (p.trans_le hr.1)).1)).1 (by rw [i]; exact add_le_add_right cu.le _)
    exact c₀.trans (by linarith only [(start_range k).2])
  obtain ⟨L,o,l⟩ := v.launch_cut hk he hc cu hR h
  have g := (w.order o le_rfl p).trans (l _ ⟨p,min_le_right _ _⟩)
  have U : π / 4 + n * π ∈ Icc (H 0) (H e) :=
    ⟨z₀.trans (le_add_of_nonneg_right (by positivity)),
      j.trans (finite_order p y w.step (d (e,x)) (by rw [i]; exact g))⟩
  obtain ⟨E,i₁,k₁⟩ := intermediate_value_Icc he.1 m.continuousOn U
  exact ⟨E,i₁,f (E,x),d _,fun r hr =>
    cutoff_bounds n p ((min_le_left a R).trans hr.1) (hr.2.trans u)
      ⟨i₁.1,i₁.2.trans he.2⟩ (v.phase k hk) v h hc cu (d _) (i _) k₁⟩

end Zitter.BoundElectron.Parity
