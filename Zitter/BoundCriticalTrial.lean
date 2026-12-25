/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityOrder

/-!
# A unique regular phase on the entire sub-threshold energy axis
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem wide_cut (hk : k ≤ -1 ∨ 1 ≤ k) (u : z < 1) (l : a ≤ 0) :
    ∃ c R : ℝ, 0 < c ∧ c < π / 4 ∧ 0 < R ∧ (2 - a) * R + z ≤ |k| * sin (2 * c) := by
  obtain ⟨c,R,p,t,q,h⟩ := phase_cut hk u
  have i : 0 < 2 - a := by linarith only [l]
  refine ⟨c,2 * R / (2 - a),p,t,by positivity,?_⟩
  rwa [mul_div_cancel₀ _ i.ne']

open Classical in
def trial (k e : ℝ) (V : ℝ → ℝ) : ℝ → ℝ :=
  if h : ∃ F, Shot k e V F then h.choose else 0

theorem Electric.trial_wide (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k)
    (al : a ≤ 0) (he : e ∈ Icc a (1 - a)) :
    Shot k e V (trial k e V) := by
  obtain ⟨c,R,p,u,hR,h⟩ := wide_cut hk v.subcritical al
  obtain ⟨F,f,_⟩ := v.launch_wide hk al he p u hR h
  have b : ∃ F, Shot k e V F := ⟨F,f⟩
  rw [trial,dite_eq_left b]
  exact b.choose_spec

theorem Electric.trial_spec (v : Electric z V Z) (hk : k ≤ -1 ∨ 1 ≤ k) (he : e ≤ 1) :
    Shot k e V (trial k e V) :=
  v.trial_wide hk (min_le_left 0 e) ⟨min_le_right _ _,by
    linarith only [he,min_le_left (0 : ℝ) e]⟩

theorem Shot.agree (h : Shot k e V F) (g : Shot k e V G) (hr : 0 < r) : F r = G r :=
  le_antisymm (h.order g le_rfl hr) (g.order h le_rfl hr)

theorem Shot.band_wide (h : Shot k e V F) (v : Electric z V Z)
    (al : a ≤ 0) (he : e ∈ Icc a (1 - a))
    (p : 0 < c) (u : c < π / 4) (hR : 0 < R) (w : (2 - a) * R + z ≤ |k| * sin (2 * c))
    (i : r ∈ Ioc 0 R) : F r ∈ Icc (startAngle k - c) (startAngle k + c) := by
  obtain ⟨G,g,b⟩ := v.launch_wide h.index al he p u hR w
  rw [h.agree g i.1]
  exact b r i

theorem Shot.band (h : Shot k e V F) (v : Electric z V Z)
    (al : a ≤ 0) (he : e ∈ Icc a 1)
    (p : 0 < c) (u : c < π / 4) (hR : 0 < R) (w : (2 - a) * R + z ≤ |k| * sin (2 * c))
    (i : r ∈ Ioc 0 R) : F r ∈ Icc (startAngle k - c) (startAngle k + c) :=
  h.band_wide v al ⟨he.1,by linarith only [he.2,al]⟩ p u hR w i

end Zitter.BoundElectron.Parity
