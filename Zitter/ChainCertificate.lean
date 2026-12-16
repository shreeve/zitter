/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainReading
import Zitter.ChainResummed

/-!
# From either spin measurement to the least term and finite-order bound

The masses, the coupling and the specified QED diagram rules are the
physical inputs. The certificate refers to repeated one-loop insertions
on the original photon line.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


open Breit

variable {m u v R : ℝ} {A : ℝ → ℝ}

/-- End-to-end electron-only result. The variable n counts insertions.
The first loop is the outer magnetic vertex. -/
theorem electron_certificate (hm : 0 < m) (hR : R ∈ Icc 137.035 137.037)
    (uv : Tendsto A (𝓝[>] 0) atTop) :
    ∃ f : ℕ → ℝ,
      (∀ a n w, IsReading electron m (1/R) A a n w ↔ w = f n) ∧
      (∀ n ≠ 2583, f 2583 < f n) ∧ Tendsto f atTop atTop := by
  have p : 0 < R := by linarith [hR.1]
  refine ⟨contribution electron (1/R), reading_iff electron hm (by positivity) uv,
    ?_,
    terms_grow _ (by positivity)⟩
  have g := electron_turn hR
  generalize (2583 : ℕ) = k at g ⊢
  exact unique_minimum _ g

/-- One common sequence for either spin axis, defined by the real-time
readings. The least term, divergence, finite truncation change and the
comparison with the cutoff integral all refer to this same sequence.
Only the last comparison involves a finite momentum cutoff. -/
theorem three_lepton_certificate (hm : 0 < m)
    (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
    (hv : v ∈ Icc (0.000287566 : ℝ) 0.000287604)
    (hR : R ∈ Icc 137.035 137.037) (uv : Tendsto A (𝓝[>] 0) atTop) :
    let S := leptons hu hv
    ∃ f : ℕ → ℝ,
      (∀ a n w, IsReading S m (1/R) A a n w ↔ w = f n) ∧
      (∀ n ≠ 861, f 861 < f n) ∧ Tendsto f atTop atTop ∧
      10 ^ 20 * (∑ i ∈ Finset.Icc 5 861, f i) ∈ Ioo (5 : ℝ) 6 ∧
      ∀ T ∈ Icc (24 : ℝ) 400, ∃ s : ℝ,
        HasSum (fun n => ∫ t in Ioo 0 T, termAt S (1/R) n t) s ∧
        10 ^ 20 * (s - ∑ i ∈ Finset.range 5, f i) ∈ Ioo (5 : ℝ) 6 := by
  have p : 0 < R := by linarith [hR.1]
  have t := three_turn (leptons hu hv) rfl (lepton_floor hu hv) hR
  refine ⟨contribution (leptons hu hv) (1/R),reading_iff (leptons hu hv) hm (by positivity) uv,
    ?_,
    terms_grow _ (by positivity), after_five hu hv hR,
    fun T hT => ⟨_, cutoff_after_five hu hv hR hT⟩⟩
  generalize (861 : ℕ) = k at t ⊢
  exact unique_minimum _ t

end Zitter.BubbleChain
