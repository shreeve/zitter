/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCoulombGap
import Zitter.BoundTinPrediction

/-!
# A size-independent, sharp upper bound on the lowest spin-orbit interval
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The point-nucleus fine-structure interval in rest-energy units.
The physical orbital quantum number k is an integer ≥ 1. -/
def pointGap (z k : ℝ) :=
  let g := √(k ^ 2 - z ^ 2)
  root (z / (k + 1)) - (g + 1) / √(k ^ 2 + 1 + 2 * g)

theorem pointGap_zero (hk : 1 ≤ k) : pointGap 0 k = 0 := by
  have l := zero_lt_one.trans_le hk
  unfold pointGap
  simp only [zero_div, ne_eq, root, zero_pow,
    OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, Real.sqrt_one,
    Real.sqrt_sq l.le, show k ^ 2 + 1 + 2 * k = (k + 1) ^ 2 by ring,
    Real.sqrt_sq (show 0 ≤ k + 1 by positivity), div_self (by positivity : k + 1 ≠ 0),
    sub_self]

theorem Channel.circular_unique (h : Channel (-n) 1 E V P Q)
    (p : ∀ r, 0 < r → 0 < P r)
    (a : Tendsto V atTop (𝓝 0)) (ha : 0 < t) (hu : t < 1)
    (u : ∀ r, 0 < r → Q r / P r = ratio t) :
    EqOn V (point (n * t)) (Ioi 0) ∧ E = root t := by
  have y (r : ℝ) (hr : 0 < r) : V r = point (n * t) r + (E - root t) := by
    have d : HasDerivAt (fun s => Q s / P s) 0 r :=
      (hasDerivAt_const r (ratio t)).congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds hr] with s hs using u s hs)
    have q := (h.turn hr (p r hr)).unique d
    rw [u r hr, (circular_turn n ha hu hr).1] at q
    have f := (mul_eq_zero.mp q).resolve_left (by positivity)
    linarith only [f]
  have b := shifted_zero a (n * t) (E - root t) y
  exact ⟨b.1, sub_eq_zero.mp b.2⟩

/-- Sharp and rigid. No density, support, moment or small-radius
hypothesis. The reference roots may be supplied as algebraic numbers. -/
theorem spinOrbit_max_aux (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (h : μ.real univ = z) (hg : 0 < g) (hp : 0 < u)
    (a : g ^ 2 = k ^ 2 - z ^ 2) (d : u ^ 2 = k ^ 2 + 1 + 2 * g) :
    let t := z / (k + 1)
    let δ := root t - (g + 1) / u
    spinOrbitGap μ k ≤ δ ∧ (spinOrbitGap μ k = δ ↔ μ = singleShell z 0) := by
  intro t δ
  have j : 0 < μ.real univ := by rwa [h]
  have i : μ.real univ < 1 := by rwa [h]
  have kp := zero_lt_one.trans_le hk
  have tn : (k + 1) * t = z := mul_div_cancel₀ _ (by positivity)
  obtain ⟨ta,tb,_⟩ := pair_parameters hk hz hu hg hp a d
  obtain ⟨l, x, P, Q, f, fl, fp, _⟩ := channel_minimum μ (Or.inr hk) j i
  obtain ⟨_, y, A, D, m, ml, mp, _⟩ :=
    channel_minimum μ (k := -(k + 1)) (Or.inl (by linarith)) j i
  have w := shells_above_point μ
  rw [h] at w
  have r₁ := m.circular_floor ml (by linarith only [y.1]) ta tb
    (fun r hr => by rw [show (k + 1) * (z / (k + 1)) = z from tn]; exact w r hr)
  rw [one_mul] at r₁
  have q := f.coulomb_gap fl m ml (fun r hr => (fp r hr).1)
    (fun r hr => ⟨(mp r hr).1, (mp r hr).2.2 (by linarith)⟩)
    (spherical_source μ).1 r₁ (by linarith only [x.1]) hk hz hu hg hp a d
  refine ⟨q.1, ?_, ?_⟩
  · intro eq
    have o := m.circular_unique (fun r hr => (mp r hr).1) (shells_vanish μ) ta tb (q.2 eq)
    change EqOn (shells μ) (point ((k + 1) * t)) (Ioi 0) ∧ _ at o
    rw [tn] at o
    exact shells_injective μ _ (o.1.trans (shells_atom z hz).symm)
  intro eq
  have b : EqOn (shells μ) (point z) (Ioi 0) := by rw [eq]; exact shells_atom z hz
  obtain ⟨o,ol,_⟩ := nodal_point hk hz hg hp a d
  have r₂ : channelEnergy μ k ≤ (g + 1) / u := by
    apply l.2
    refine ⟨by linarith only [show 0 < (g + 1) / u by positivity], _, _, ?_, ol⟩
    refine ⟨o.index, fun r hr => ?_, fun r hr => ?_⟩
    · rw [b hr]
      exact o.upper r hr
    rw [b hr]
    exact o.lower r hr
  exact le_antisymm q.1 (sub_le_sub r₁ r₂)

end Zitter.BoundElectron
