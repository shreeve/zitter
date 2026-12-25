/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertRangeA
import Zitter.BoundCertRangeB
import Zitter.BoundCertRangeC
import Zitter.BoundCertRangeD
import Zitter.BoundCertRangeE
import Zitter.BoundCertRangeF
import Zitter.BoundCertRangeG

/-!
# A charge-independent test on three screening lengths
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


open Cert

/-- A test for any subcritical charge. Either the two 2P thresholds
are close together, or the 2S threshold is low relative to 2P(3/2).
Only ratios matter, so there is no choice of unit in the condition. -/
theorem second_shell_ratios (h : z ∈ Ioo (0 : ℝ) 1) :
    0.9947 * scaledLength z (-2) 0 < scaledLength z 1 0 ∨
    scaledLength z (-1) 1 < 0.70585 * scaledLength z (-2) 0 := by
  rcases le_total z 0.155 with a|a
  · left
    obtain ⟨p,q⟩ := bracketA h ⟨h.1.le,a⟩
    linarith only [p,q]
  rcases le_total z 0.17 with b|b
  · left
    obtain ⟨p,q⟩ := bracketB h ⟨a,b⟩
    linarith only [p,q]
  right
  rcases le_total z 0.185 with c|c
  · obtain ⟨p,q⟩ := bracketC h ⟨b,c⟩
    linarith only [p,q]
  rcases le_total z 0.22 with d|d
  · obtain ⟨p,q⟩ := bracketD h ⟨c,d⟩
    linarith only [p,q]
  rcases le_total z 0.35 with e|e
  · obtain ⟨p,q⟩ := bracketE h ⟨d,e⟩
    linarith only [p,q]
  rcases le_total z 0.7 with f|f
  · obtain ⟨p,q⟩ := bracketF h ⟨e,f⟩
    linarith only [p,q]
  obtain ⟨p,q⟩ := bracketG h ⟨f,h.2.le⟩
  linarith only [p,q]

/-- Even an arbitrary common rescaling and a freely chosen coupling
cannot bring these three reference numbers within 0.0025 of the model
simultaneously. The order here is 2S, 2P(1/2), 2P(3/2). -/
theorem second_shell_mismatch (h : z ∈ Ioo (0 : ℝ) 1) (p : 0 < c) :
    0.0025 < |c * scaledLength z (-1) 1 - 3.2048| ∨
    0.0025 < |c * scaledLength z 1 0 - 4.5047| ∨
    0.0025 < |c * scaledLength z (-2) 0 - 4.5342| := by
  by_contra! j
  rcases second_shell_ratios h with t|t
  · linarith only [mul_lt_mul_of_pos_left t p,(abs_le.mp j.2.1).2,(abs_le.mp j.2.2).1]
  linarith only [mul_lt_mul_of_pos_left t p,(abs_le.mp j.1).1,(abs_le.mp j.2.2).2]

/-- Put the loss of the 2P(3/2) gap level at unit length. If 2P(1/2)
binds at 99.47 percent of that length, then 2S already binds at
70.585 percent of it. -/
theorem second_shell_test (h : z ∈ Ioo (0 : ℝ) 1) (r : ℝ)
    (t : r = scaledLength z (-2) 0)
    (v : ∃ e, StateAt 0 true 0 (screenedAtom z (0.9947 * r)) e) :
    ∃ e, StateAt 0 false 1 (screenedAtom z (0.70585 * r)) e := by
  subst r
  have a : 0 < scaledLength z (-2) 0 :=
    mul_pos h.1 ((debye_cloud h.1 h.2).positive (by norm_num) _)
  rw [debye_state h.1 h.2 (by positivity)] at v
  rw [debye_state h.1 h.2 (by positivity)]
  have w := second_shell_ratios h
  norm_num [signedMass] at v w ⊢
  exact w.resolve_left (fun i => v.not_ge i.le)

end Zitter.BoundElectron.Parity
