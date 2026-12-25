/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityAllowed
import Zitter.BoundParityCounting

/-!
# Binding in the higher spin channel forces binding in its lower partner
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem spin_separate (v : Electric z V Z)
    (w : ∃ x, 0 < x ∧ 0 < Z x) (hk : 1 ≤ k)
    (f : Mode k n e V F) (g : Mode (-(k + 1)) n e V G) : False := by
  have h : SpinPair k e V F G := ⟨hk,⟨f.energy.1,f.energy.2.le⟩,f.toShot,g.toShot⟩
  have y (x : ℝ) (hx : 0 < x) := one_pos.trans_le (v.one f.energy.1 hx)
  have c : ContinuousOn (fun x => spin k e V F G x / factor e V x) (Ioi 0) :=
    (spin_continuous g.channel f.channel v).div
      (continuousOn_const.sub v.cont) (fun _ hx => (y _ hx).ne')
  have l (r : ℝ) (hr : 0 < r) (p : 0 < cos (G r) * cos (F r)) :
      0 < (2 * k + 1) * large (-(k + 1)) G r * large k F r / (r ^ 3 * factor e V r ^ 2) := by
    rw [mul_assoc,large,large,mul_mul_mul_comm (exp _) (cos _)]
    exact div_pos (mul_pos (by linarith only [hk]) (mul_pos (radiusProduct_pos _ _ _ _) p))
      (mul_pos (pow_pos hr _) (pow_pos (y _ hr) _))
  obtain ⟨r,hr,j,p⟩ := v.outer_force f.energy.2 w
  have d (s : ℝ) (i : r ≤ s) : 0 < cos (G s) * cos (F s) ∧ -π < G s - F s := by
    have hs := hr.trans_le i
    have u := j.trans_le ((v.phase _ f.index).potential hr hs i)
    exact outer_product (g.outer v hs u) (f.outer v hs u)
  have b := flat_after c (fun _ hx => spin_ratio g.channel f.channel v f.energy.1 hx)
    (spin_right f g v) hr
    (div_nonneg (h.tie_sign v hr (d r le_rfl).1 (d r le_rfl).2) (y _ hr).le)
    (fun x hx => by
      rw [mul_div_right_comm]
      exact mul_nonneg (l _ (hr.trans_le hx) (d _ hx).1).le (v.field _ (hr.trans_le hx)).1)
  rw [mul_div_right_comm] at b
  exact b.not_gt (mul_pos (l _ hr (d _ le_rfl).1) p)

theorem lower_spin (v : Electric z V Z) (w : ∃ x, 0 < x ∧ 0 < Z x)
    (hk : 1 ≤ k) (g : Mode (-(k + 1)) n e V G) :
    ∃ E < e, ∃ F, Mode k n E V F := by
  obtain ⟨F,f⟩ := v.launch (.inr hk) ⟨g.energy.1,g.energy.2.le⟩
  have h : SpinPair k e V F G := ⟨hk,⟨g.energy.1,g.energy.2.le⟩,f,g.toShot⟩
  have a : ∃ E ≤ e, ∃ H, Mode k n E V H := by
    by_contra i
    have t := half_pos (edge_bounds g.energy).1
    have y : edge e / 2 + n * π < edge e + n * π := by linarith only [t]
    apply h.no_lead v t
    filter_upwards [f.absent v g.energy i,g.far.eventually (lt_mem_nhds y)] with r hr p
    linarith only [hr,p]
  obtain ⟨E,i,H,b⟩ := a
  exact ⟨E,i.lt_of_ne (fun j => spin_separate v w hk (j ▸ b) g),H,b⟩

end Zitter.BoundElectron.Parity
