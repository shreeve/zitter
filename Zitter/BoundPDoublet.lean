/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSpectralGap

/-!
# An inequality between the two 2p energies alone
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem p_spectral_algebra (he : 0 < e) (hE : E ∈ Ioo (0 : ℝ) 1)
    (hz : circularCharge 2 E < 1)
    (p : 0 < a)
    (u : a = (√(1 - circularCharge 2 E ^ 2) + 1) /
      √(2 + 2 * √(1 - circularCharge 2 E ^ 2))) (b : a ≤ e) :
    1 < 2 * e ^ 2 ∧ E ^ 2 - e ^ 2 ≤ (1 - e ^ 2) ^ 2 ∧
    (E ^ 2 - e ^ 2 = (1 - e ^ 2) ^ 2 ↔ a = e) := by
  let g := √(1 - circularCharge 2 E ^ 2)
  have t : 0 < circularCharge 2 E := mul_pos two_pos (root_pos hE.1 hE.2)
  have i : 0 < g := root_pos t hz
  have j : g ^ 2 = 4 * E ^ 2 - 3 := by
    rw [show g ^ 2 = 1 - circularCharge 2 E ^ 2 from root_sq t hz,
      circularCharge,mul_pow,root_sq hE.1 hE.2]
    ring
  have w : 2 * a ^ 2 - 1 = g := by
    rw [u]
    change 2 * ((g + 1) / √(2 + 2 * g)) ^ 2 - 1 = g
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have k := pow_le_pow_left₀ p.le b 2
  have q : g ≤ 2 * e ^ 2 - 1 := by linarith only [k,w]
  have l := pow_le_pow_left₀ i.le q 2
  refine ⟨by linarith only [q,i],by linarith only [j,l],?_,?_⟩
  · intro d
    have y : (2 * e ^ 2 - 1) ^ 2 = g ^ 2 := by linarith only [d,j]
    have v := (pow_left_inj₀ (i.le.trans q) i.le (by decide : (2 : ℕ) ≠ 0)).mp y
    exact (pow_left_inj₀ p.le he.le (by decide : (2 : ℕ) ≠ 0)).mp
      (by linarith only [w,v])
  rintro rfl
  rw [← w] at j
  linarith only [j]

/-- E and e include the rest energy, with m = 1. The inequality
contains no charge, length scale, wavefunction or physical constant.
Only a point nucleus saturates it. -/
theorem p_doublet (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    let e := channelEnergy μ 1
    let E := channelEnergy μ (-2)
    e < E ∧ 1 < 2 * e ^ 2 ∧ E ^ 2 - e ^ 2 ≤ (1 - e ^ 2) ^ 2 ∧
      (E ^ 2 - e ^ 2 = (1 - e ^ 2) ^ 2 ↔ μ = singleShell (μ.real univ) 0) := by
  intro e E
  have i : e ∈ Ioo (0 : ℝ) 1 := (channel_minimum μ (k := 1) (by norm_num) hz hu).2.1
  have j : E ∈ Ioo (0 : ℝ) 1 := (channel_minimum μ (k := -2) (by norm_num) hz hu).2.1
  let z := circularCharge 2 E
  obtain ⟨p,_,q⟩ := circular_charge (n := 2) (by norm_num) hz hu
  have t : z < 1 := p.2.trans_lt hu
  let a := (√(1 - z ^ 2) + 1) / √(2 + 2 * √(1 - z ^ 2))
  have v := spinOrbit_spectral le_rfl hz hu
  dsimp only at v
  simp only [one_pow, show (1 : ℝ) + 1 = 2 by norm_num] at v
  have l := p_spectral_algebra i.1 j t (a := a) (by unfold a; positivity) rfl v.1
  have y := spinOrbit_pos le_rfl hz hu
  rw [spinOrbitGap,show (1 : ℝ) + 1 = 2 by norm_num] at y
  refine ⟨sub_pos.mp y, l.1, l.2.1, l.2.2.trans (v.2.1.trans ?_)⟩
  constructor
  · intro w
    have h : μ.real univ = z := (congrArg (fun ν => ν.real univ) w).trans (single_total p.1.le _)
    exact w.trans (congrArg (fun x => singleShell x 0) h.symm)
  intro w
  exact w.trans (congrArg (fun x => singleShell x 0) (q.mpr w).symm)

end Zitter.BoundElectron
