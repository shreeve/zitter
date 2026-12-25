/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityUpper

/-!
# Strict forward rotation near the lower vertical direction
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem scaled_field (k e : ℝ) (V : ℝ → ℝ) (x : ℝ) (hr : 0 < r) :
    r * phaseField k e V r x = r * (e - cos (2*x)) + effective V r + k * sin (2*x) := by
  unfold phaseField effective
  field_simp
  ring

theorem early_growth (p : Source V) (he : 0 < e) (k : ℝ)
    (a : -(π / 2) < x) (b : x ≤ -(π / 4)) (hr : 0 < r) (i : r < s) :
    r * phaseField k e V r x < s * phaseField k e V s x := by
  have u := hr.trans i
  have j := cos_nonpos_of_pi_div_two_le_of_le (x := -(2 * x))
    (by linarith only [b]) (by linarith only [a,pi_pos])
  rw [cos_neg] at j
  rw [scaled_field _ _ _ _ hr,scaled_field _ _ _ _ u]
  exact add_lt_add_left (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_right i (sub_pos.mpr (j.trans_lt he))) (p.charge hr u i.le)) _

theorem early_decrease (e : ℝ) (V : ℝ → ℝ) (hk : 0 < k) (hr : 0 < r)
    (a : -(π / 2) < x) (b : y ≤ -(π / 4)) (i : x ≤ y) :
    phaseField k e V r y ≤ phaseField k e V r x := by
  have j := cos_le_cos_of_nonneg_of_le_pi (x := -(2*y)) (y := -(2*x))
    (by linarith only [b,pi_pos]) (by linarith only [a]) (by linarith only [i])
  rw [cos_neg,cos_neg] at j
  have w := sin_le_sin_of_le_of_le_pi_div_two (x := 2*x+π) (y := 2*y+π)
    (by linarith only [a,pi_pos]) (by linarith only [b]) (by linarith only [i])
  rw [sin_add_pi,sin_add_pi,neg_le_neg_iff] at w
  exact add_le_add (sub_le_sub_left j _) (mul_le_mul_of_nonneg_left w (div_pos hk hr).le)

theorem Shot.low (h : Shot k e V F) (hk : 0 < k) :
    ∀ᶠ r in 𝓝[>] 0, F r < -(π / 4) := by
  obtain ⟨c,_,u,p⟩ := h.origin
  simp only [startAngle,ite_eq_right hk.not_gt] at p
  filter_upwards [p] with r i
  linarith only [(abs_le.mp i).2,u]

theorem Mode.early {n : ℕ} (h : Mode k n e V F) (v : Electric z V Z) (p : Source V)
    (hk : 0 < k) (hr : 0 < r) (b : F r ≤ -(π / 4)) : 0 < phaseField k e V r (F r) := by
  by_contra! t
  have a := (h.bounds v hr).2.1
  have l {x y : ℝ} (hx : 0 < x) (i : x < y) :=
    early_growth p (v.above_zero h.index h.level) k a b hx i
  have j (x : ℝ) (hx : 0 < x) (i : x ≤ r) : phaseField k e V x (F r) ≤ 0 := by
    rcases i.eq_or_lt with z|z
    · rwa [z]
    exact (nonpos_of_mul_nonpos_right
      ((l hx z).le.trans (mul_nonpos_of_nonneg_of_nonpos hr.le t)) hx)
  obtain ⟨R,u,w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((h.low hk).and (Ioo_mem_nhdsGT hr))
  have i : R < r := (w (right_mem_Ioc.mpr u)).2.2
  have o := (l u i).trans_le (mul_nonpos_of_nonneg_of_nonpos hr.le t)
  have m := log_left (F := fun x => -F x) (neg_pos.mpr o) u (fun _ hx => (h.step _ hx).neg)
    (fun x hx f => by
      have g := (phase_down hx (f.trans i.le) h.step
        (fun _ hy => j _ (hx.trans_le hy.1) hy.2)).2 le_rfl
      have d := early_decrease e V hk hx a (w ⟨hx,f⟩).1.le g
      have y : x * phaseField k e V x (F r) ≤ R * phaseField k e V R (F r) :=
        f.eq_or_lt.elim (fun z => z ▸ le_rfl) (fun z => (l hx z).le)
      rw [sub_le_iff_le_add,div_le_iff₀ hx]
      linarith only [y,mul_le_mul_of_nonneg_left d hx.le,hx])
  obtain ⟨x,q,g⟩ := ((h.low hk).and (m.eventually (eventually_lt_atBot 0))).exists
  linarith only [q,g,pi_pos]

end Zitter.BoundElectron.Parity
