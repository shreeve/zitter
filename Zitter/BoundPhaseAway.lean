/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPhaseLeft

/-!
# A strictly positive angular lower bound in the outer region
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

variable {c R : ℝ}

theorem log_right (hc : 0 < c) (hr : 0 < R)
    (d : ∀ x, 0 < x → HasDerivAt F (G x) x)
    (h : ∀ x, R ≤ x → G x ≤ -c) :
    Tendsto F atTop atBot := by
  have a : AntitoneOn (fun x => F x + c * x) (Ici R) :=
    downstream (D := fun x => G x + c * 1) hr
      (fun x hx => (d x hx).add ((hasDerivAt_id' x).const_mul c))
      (fun x hx => by linarith only [h x hx])
  rw [tendsto_atBot]
  intro y
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop ((F R + c * R - y) / c)]
    with x hx hy
  have u := a (mem_Ici.mpr le_rfl) hx hx
  dsimp only at u
  linarith only [u, (div_le_iff₀ hc).mp hy]

theorem phase_turn_down (h : E < 1) (j : E + 4 * c = 1)
    (hr : 0 < r) (u : (z + |k|) / c ≤ r) (w : point z r ≤ V r) (x : ℝ)
    (i : x ∈ Icc 0 c) :
    phaseField k E V r x ≤ -c := by
  have p : 0 < c := by linarith
  have a := (div_le_iff₀ p).mp u
  have b := (abs_le.mp (abs_cos_sub_cos_le 0 (2 * x))).2
  rw [cos_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg two_pos.le i.1)] at b
  have t : k * sin (2 * x) ≤ |k| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  rw [point] at w
  rw [phaseField, div_mul_eq_mul_div]
  field_simp at w ⊢
  linarith only [w, a, t, mul_le_mul_of_nonneg_right b hr.le,
    mul_le_mul_of_nonneg_right i.2 hr.le, congrArg (· * r) j]

theorem phase_away {c : ℝ} (p : 0 < c) (i : 0 < R)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (u : ∀ x, R ≤ x → 0 ≤ F x)
    (h : ∀ x, R ≤ x → ∀ y ∈ Icc 0 c, phaseField k E V x y ≤ -c)
    (j : R ≤ r) : c ≤ F r := by
  by_contra! a
  have v := i.trans_le j
  have t (x : ℝ) (hx : r ≤ x) : F x ≤ c :=
    (phase_down v hx d (fun s hs => (h s (j.trans hs.1) c
      ⟨p.le, le_rfl⟩).trans (neg_nonpos.mpr p.le))).1 a.le
  have b := log_right p v d (fun x hx => h x (j.trans hx) _ ⟨u _ (j.trans hx), t x hx⟩)
  obtain ⟨x, hx, y⟩ := ((eventually_ge_atTop R).and (b.eventually (eventually_lt_atBot 0))).exists
  exact (u x hx).not_gt y

theorem phase_tail (hz : 0 < z) (e : E < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k E V r (F r)) r)
    (t : ∀ r, 0 < r → 0 ≤ F r ∨ 0 ≤ E - 1 - V r) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ r, R ≤ r → c ≤ F r := by
  let c := (1 - E) / 4
  let R := (z + |k|) / c
  have p : 0 < c := by unfold c; linarith
  have i : 0 < R := by unfold R; positivity
  have j : E + 4 * c = 1 := by unfold c; ring
  have v (r : ℝ) (l : R ≤ r) :=
    phase_turn_down e j (i.trans_le l) l (w r (i.trans_le l)).1
  refine ⟨c, R, p, i, fun r h => phase_away p i d ?_ v h⟩
  intro x hx
  exact (t _ (i.trans_le hx)).resolve_right (fun b => by
    have y := v x hx 0 ⟨le_rfl, p.le⟩
    rw [phaseField, mul_zero, sin_zero, cos_zero] at y
    linarith only [b,y,p])

end Zitter.BoundElectron
