/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChannelFinite
import Zitter.BoundChannelExistence

/-!
# The lowest allowed energy in a fixed Dirac angular channel
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k E e z r x y a b s t u : ℝ} {V F G P Q : ℝ → ℝ}

variable {m : ℝ} {A D : ℝ → ℝ}

variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Regular energies above the lower continuum in one fixed channel,
with the rest mass set to one. No node restriction. -/
def channelLevels (k : ℝ) (V : ℝ → ℝ) : Set ℝ :=
  {E | -1 < E ∧ ∃ P Q, Channel k 1 E V P Q ∧ Regular P Q}

/-- The first level in each channel. For physical integer indices the
examples k = -1, -2, +2, -3 are 1s, 2p(3/2), 3d(3/2) and 3d(5/2). -/
def channelEnergy (μ : Measure ℝ≥0) (k : ℝ) := sInf (channelLevels k (shells μ))

theorem channel_gap_end (k : ℝ) (V : ℝ → ℝ) : -1 ∉ channelLevels k V :=
  fun h => (lt_irrefl _) h.1

theorem channel_absent (V : ℝ → ℝ) : channelLevels 0 V = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro E ⟨_, P, Q, h, _⟩
  exact no_zero_channel h

theorem channel_minimum (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hk : k ≤ -1 ∨ 1 ≤ k) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    let E := channelEnergy μ k
    IsLeast (channelLevels k (shells μ)) E ∧ E ∈ Ioo (0 : ℝ) 1 ∧
    ∃ P Q, Channel k 1 E (shells μ) P Q ∧ Regular P Q ∧
      (∀ r, 0 < r → 0 < P r ∧ Q r ≤ P r ∧ (k < 0 → 0 ≤ Q r)) ∧
      IntegrableOn (density P Q) (Ioi 0) ∧
      IntegrableOn (fun r => density P Q r / r) (Ioi 0) ∧ 0 < weight P Q := by
  obtain ⟨E, i, P, Q, h, b, p⟩ := channel_exists μ hk hz hu
  have v := (spherical_source μ).1
  have e : -1 < E := by linarith only [i.1]
  have l : IsLeast (channelLevels k (shells μ)) E := by
    refine ⟨⟨e,P,Q,h,b⟩, ?_⟩
    rintro y ⟨n, A, D, g, a⟩
    exact (h.compare b one_pos i.1 v p g a v n (fun _ _ => le_rfl)).1
  have f := orbital_spec μ one_pos hz hu
  have t := f.least_channel h b e
  dsimp only [channelEnergy]
  rw [l.csInf_eq]
  exact ⟨l, ⟨f.energy.trans_le t.1, i.2⟩, P, Q, h, b, p,
    (h.finite_iff hz hu (abs_lt.mpr ⟨e,i.2⟩) (shells_above_point μ)).mp b⟩

/-- The lowest energies strictly order pointwise ordered potentials.
Equality forces equality of the entire radial charge measures. -/
theorem channel_order (hk : k ≤ -1 ∨ 1 ≤ k)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (p : 0 < ν.real univ) (q : ν.real univ < 1)
    (v : ∀ r, 0 < r → shells μ r ≤ shells ν r) :
    channelEnergy μ k ≤ channelEnergy ν k ∧
    (channelEnergy μ k = channelEnergy ν k ↔ μ = ν) := by
  obtain ⟨_, e, P, Q, h, a, w, _⟩ := channel_minimum μ hk hz hu
  obtain ⟨_, j, A, D, f, b, _⟩ := channel_minimum ν hk p q
  have i := h.compare a one_pos e.1.le (spherical_source μ).1 w f b (spherical_source ν).1
    (by linarith only [j.1]) v
  exact ⟨i.1, fun x => shells_injective μ ν (i.2 x.symm).1, by rintro rfl; rfl⟩

end Zitter.BoundElectron
