/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseTrap

/-!
# Shooting for all angular indices on finite intervals
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

variable {c R : ℝ}

theorem phase_constraints (ha : 0 < a) (ar : a ≤ r) (rb : r ≤ b)
    (he : E ∈ Icc 0 1) (v : PhaseSource k V)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (h : 2 * R + z ≤ |k| * sin (2 * c)) (hc : 0 < c)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (i : F a = startAngle k) (j : F b ∈ Icc 0 (π / 4)) :
    F r ∈ Icc (startAngle k) (π / 4) ∧
        (0 ≤ F r ∨ 0 ≤ E - 1 - V r) ∧ (r ≤ R → F r ≤ startAngle k + c) := by
  have l := ha.trans_le ar
  have y := phase_outer l rb v d j.1
  refine ⟨⟨?_, phase_upper ha ar rb he.1 v d i j.2⟩, ?_, ?_⟩
  · exact (phase_lower ha ar he.1 v d i).elim id (fun u => (start_range k).2.trans (y u.2))
  · exact (le_total (E - 1 - V r) 0).imp_left y
  intro t
  exact (phase_down ha ar d (fun x hx => phase_near he.2 (ha.trans_le hx.1)
    (hx.2.trans t) (w _ (ha.trans_le hx.1)).1 h)).1 (by rw [i]; linarith)

theorem phase_shot (hk : k ≤ -1 ∨ 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (v : PhaseSource k V) (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (g : ContinuousOn V (Ioi 0))
    (p : ∃ y : ℝ, 0 < y ∧ ∀ x, 1 ≤ x → y ≤ effective V x)
    (h : 2 * R + z ≤ |k| * sin (2 * c)) (hc : 0 < c)
    (ha : 0 < a) (ab : a ≤ b) :
    ∃ E ∈ Icc (0 : ℝ) 1, ∃ F : ℝ → ℝ,
      (∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r) ∧
      ∀ r ∈ Icc a b, F r ∈ Icc (startAngle k) (π / 4) ∧
        (0 ≤ F r ∨ 0 ≤ E - 1 - V r) ∧ (r ≤ R → F r ≤ startAngle k + c) := by
  obtain ⟨f, i, d, t⟩ := phase_family k ha hz w g
  let x := startAngle k
  have l := phase_threshold (F := f (1, x)) (k := k) p (d (1, x))
  obtain ⟨B, u, j⟩ := ((eventually_ge_atTop b).and (l.eventually (eventually_ge_atTop 0))).exists
  have y := ab.trans u
  let H := fun E => f (E, x) B
  have q : Continuous H := (t B (ha.trans_le y)).comp (continuous_id.prodMk continuous_const)
  have z₀ : H 0 ≤ π / 4 := by
    have c₀ := (phase_down (F := f (0, x)) (k := k) (E := 0) (V := V)
      ha y (d (0,x)) (fun r hr => phase_zero hk hu (ha.trans_le hr.1)
        (w _ (ha.trans_le hr.1)).1)).1 (by rw [i]; dsimp only [x]; linarith [pi_pos])
    exact c₀.trans (by linarith only [(start_range k).2])
  obtain ⟨E, e, k₁⟩ := end_value q zero_le_one (by positivity : 0 ≤ π / 4) z₀ j
  refine ⟨E, e, f (E, x), d _, fun r hr => ?_⟩
  exact phase_constraints ha hr.1 (hr.2.trans u) e v w h hc (d (E,x)) (i _) k₁

end Zitter.BoundElectron
