/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParitySqueeze

/-!
# Screening forces the opposite order at every radial excitation
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem Pair.cannot_close (h : Pair k e V F G) (f : Mode k n e V F) (v : Electric z V Z)
    (w : ∀ r, 0 < r → response k F G r < 0)
    (t : Tendsto (fun r => G r - F r) atTop (𝓝 0)) : False := by
  have g : Mode (-k) n e V G := by
    refine ⟨h.minus,f.energy,?_⟩
    simpa using! t.add f.far
  have j := (continuous_cos.tendsto _).comp t
  rw [cos_zero] at j
  obtain ⟨R,i⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (j.eventually (lt_mem_nhds one_pos)))
  have a := (i R le_rfl).1
  apply (w _ a).not_ge
  apply from_right a (both_decay f g v).1 (fun _ hr => h.step hr)
  intro s b
  rw [overlap_eq]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_pos (product_pos _ _ _ _) (i s b).2).le) (sq_nonneg _)

theorem shield_order (v : Electric z V Z) (m : AntitoneOn Z (Ioi 0))
    (hk : 0 < k) (f : Mode k n e V F) (g : Mode (-k) (n + 1) E V H) :
    E ≤ e ∧ (e = E → ∀ r s, 0 < r → r ≤ s → Z r ≤ Z s) := by
  have j : MonotoneOn (fun x => -1 * Z x) (Ioi 0) := by simpa using m.neg
  constructor
  · by_contra! i
    obtain ⟨G,l⟩ := v.launch g.index ⟨f.energy.1,f.energy.2.le⟩
    have h : Pair k e V F G := ⟨hk,f.toShot,l⟩
    obtain ⟨u,y,a⟩ := exists_between (show π + edge E - edge e < π by
      linarith only [edge_strict f.energy g.energy i])
    have b := g.far.sub f.far
    rw [show edge E + ((n + 1 : ℕ) : ℝ) * π - (edge e + (n : ℝ) * π) =
      π + edge E - edge e by push_cast; ring] at b
    have q : ∀ᶠ x in atTop, G x - F x ∈ Ioo 0 u := by
      filter_upwards [eventually_gt_atTop 0,b.eventually (gt_mem_nhds y)] with r hr t
      exact ⟨(arctan_pos.mpr (div_pos hk hr)).trans (sub_pos.mp (h.ahead hr)),
        lt_of_le_of_lt (sub_le_sub_right (l.order g.toShot i.le hr) _) t⟩
    have w (r : ℝ) (hr : 0 < r) : response k F G r < 0 :=
      h.trapped (by
        filter_upwards [q,eventually_gt_atTop 0] with s t hs
        exact (sub_lt_self _ (arctan_pos.mpr (div_pos hk hs))).trans (t.2.trans a)) hr
    have p (r : ℝ) (hr : 0 < r) : 0 ≤ flux k e V Z F G r := by
      simpa using h.sign v j hr (fun _ hx => (w _ hx.1).le)
    exact h.cannot_close f v w (squeeze_phase a q (fun _ hy => f.squeeze v hk p hy))
  intro i r s hr t
  subst E
  have h : Pair k e V F H := ⟨hk,f.toShot,g.toShot⟩
  simpa using h.rigid v j f g (fun _ hx => h.tie f g hx) hr t

end Zitter.BoundElectron.Parity
