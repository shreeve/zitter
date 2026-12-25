/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalTest
import Zitter.BoundParityPrefix

/-!
# Length-dependent screened fields with short tails
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


/-- A family B(D,r) of electric potentials and C(D,r) of enclosed
charges. D is a positive length. The bounds are verified below for
the Debye potential, with no spectral condition in the definition. -/
structure Cloud (z : ℝ) (B C : ℝ → ℝ → ℝ) : Prop where
  electric : ∀ {d}, 0 < d → Electric z (B d) (C d)
  fall : ∀ {d}, 0 < d → AntitoneOn (C d) (Ioi 0)
  drop : ∀ {d}, 0 < d → ∃ r s, 0 < r ∧ r ≤ s ∧ C d s < C d r
  live : ∀ {d r}, 0 < d → 0 < r → 0 < C d r
  length : ∀ {d D r : ℝ}, 0 < d → d ≤ D → 0 < r → B D r ≤ B d r
  lip : ∀ {d D r : ℝ}, 0 < d → 0 < D → 0 < r → |B D r - B d r| ≤ |z / d - z / D|
  deep : ∀ {d r}, 0 < d → 0 < r → B d r ≤ point z r + z / d
  short : ∀ {d r}, 0 < d → 0 < r → -B d r * r ^ 2 ≤ z * d
  tail : ∀ {d}, 0 < d → Tendsto (fun r => -B d r * r ^ 2) atTop (𝓝 0)

theorem Cloud.pos (h : Cloud z B C) : 0 < z := (h.electric one_pos).pos
theorem Cloud.subcritical (h : Cloud z B C) : z < 1 := (h.electric one_pos).subcritical

/-- Gap binding at a specified angular and radial label. -/
def Binds (k : ℝ) (n : ℕ) (V : ℝ → ℝ) := ∃ e F, Mode k n e V F

theorem Cloud.more (h : Cloud z B C) (hk : k ≤ -1 ∨ 1 ≤ k)
    (hd : 0 < d) (i : d ≤ b) (j : Binds k n (B d)) : Binds k n (B b) := by
  have v := h.electric hd
  have w := h.electric (hd.trans_le i)
  obtain ⟨r,hr,t⟩ := (v.test hk n).mp j
  exact (w.test hk n).mpr ⟨r,hr,t.trans_le ((v.trial_spec hk le_rfl).local_order
    (w.trial_spec hk le_rfl) (fun _ hx => sub_le_sub_left (h.length hd i hx.1) _) hr)⟩

end Zitter.BoundElectron.Parity
