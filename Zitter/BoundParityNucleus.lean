/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityWindow

/-!
# Opposite parities split strictly for every extended positive nucleus
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem paired_limit (f : Mode k n e V F) (g : Mode (-k) (n + 1) E V G) :
    Tendsto (relative k F G) atTop (𝓝 (π + edge E - edge e)) := by
  have h := (g.far.sub f.far).sub (tilt_limit k)
  rw [show edge E + ((n + 1 : ℕ) : ℝ) * π - (edge e + (n : ℝ) * π) - 0 =
    π + edge E - edge e by push_cast; ring] at h
  exact h

theorem Pair.ceiling (h : Pair k e V F G) (f : Mode k n e V F) (g : Mode (-k) (n + 1) E V H)
    (p : ∀ x, 0 < x → response k F G x < 0) : e ≤ E := by
  by_contra! j
  have w : π + edge E - edge e ≤ π := by
    apply le_of_tendsto (paired_limit f g)
    filter_upwards [eventually_gt_atTop 0] with r hr
    have a := g.order h.minus j.le hr
    have b := h.below p hr
    unfold relative at *
    linarith only [a,b]
  linarith only [edge_strict g.energy f.energy j,w]

theorem charge_order (v : Electric z V Z) (p : Source V)
    (c : ConcaveOn ℝ (Ioi 0) (effective V)) (m : MonotoneOn Z (Ioi 0))
    (hk : 0 < k) (f : Mode k n e V F) (g : Mode (-k) (n + 1) E V H) :
    e ≤ E ∧ (e = E → ∀ r s, 0 < r → r ≤ s → Z s ≤ Z r) := by
  have t (x : ℝ) (hx : 0 < x) := f.turn v p c hk hx
  constructor
  · obtain ⟨G,l⟩ := v.launch g.index ⟨f.energy.1,f.energy.2.le⟩
    have h : Pair k e V F G := ⟨hk,f.toShot,l⟩
    exact h.ceiling f g (fun _ hr => h.negative v m t hr)
  intro j r s hr i
  subst E
  have h : Pair k e V F H := ⟨hk,f.toShot,g.toShot⟩
  simpa using h.rigid v (a := 1) (by simpa using m) f g (fun _ hx => h.negative v m t hx) hr i

/-- At each principal label and fixed total angular momentum,
the larger orbital angular momentum lies strictly lower. -/
theorem extended_order (p : 0 < μ.real univ) (u : μ.real univ < 1)
    (w : μ ≠ singleShell (μ.real univ) 0) (hk : 1 ≤ k) (n : ℕ) :
    energyAt k (shells μ) n < energyAt (-k) (shells μ) (n + 1) := by
  have v := charge_field p u
  obtain ⟨F,f⟩ := v.mode (.inr hk) n
  obtain ⟨G,g⟩ := v.mode (.inl (neg_le_neg hk)) (n + 1)
  have i := charge_order v.toElectric (spherical_source μ).1 (spherical_source μ).2
    ((inside_mono μ).monotoneOn _) (one_pos.trans_le hk) f g
  obtain ⟨r,s,hr,j,t⟩ := inside_rises w
  exact i.1.lt_of_ne (fun a => t.not_ge (i.2 a r s hr j))

end Zitter.BoundElectron.Parity
