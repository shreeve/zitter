/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCircularCharge

/-!
# An optimal bound using one level and no value for the charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Replace the entire charge by a point charge chosen to match the upper
level exactly. This gives the greatest possible separation even among
nuclei of different total charges. -/
theorem spinOrbit_spectral (hk : 1 ≤ k) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    let n := k + 1
    let E := channelEnergy μ (-n)
    let z := circularCharge n E
    let g := √(k ^ 2 - z ^ 2)
    let e := (g + 1) / √(k ^ 2 + 1 + 2 * g)
    e ≤ channelEnergy μ k ∧ (e = channelEnergy μ k ↔ μ = singleShell z 0) ∧
      spinOrbitGap μ k ≤ pointGap z k := by
  intro n E z g e
  have np : 1 ≤ n := by unfold n; linarith
  have nj := zero_lt_one.trans_le np
  obtain ⟨p,j,_⟩ := circular_charge np hz hu
  have zp : 0 < z := p.1
  have zq : z < 1 := p.2.trans_lt hu
  have jt : E = root (z / n) := j
  let u := √(k ^ 2 + 1 + 2 * g)
  have a : 0 < k ^ 2 - z ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ (zq.trans_le hk) zp.le (by decide))
  have gp : 0 < g := Real.sqrt_pos_of_pos a
  have up : 0 < u := by unfold u; positivity
  obtain ⟨_, x, P, Q, h, l, hp, _⟩ := channel_minimum μ (Or.inr hk) hz hu
  obtain ⟨_, _, A, D, f, m, q, _⟩ :=
    channel_minimum μ (k := -n) (Or.inl (by linarith)) hz hu
  have v := h.coulomb_gap l f m (fun r hr => (hp r hr).1)
    (fun r hr => ⟨(q r hr).1, (q r hr).2.2 (by linarith)⟩)
    (spherical_source μ).1 jt.ge (by linarith only [x.1]) hk zp zq gp up
    (Real.sq_sqrt a.le) (Real.sq_sqrt (by positivity))
  have i : E - channelEnergy μ k ≤ root (z / n) - e := v.1
  refine ⟨by linarith only [i,jt], ⟨?_,?_⟩,v.1⟩
  · intro eq
    have tp := div_pos zp nj
    have tq := (div_lt_one nj).mpr (zq.trans_le np)
    have y := f.circular_unique (fun r hr => (q r hr).1) (shells_vanish μ) tp tq
      (v.2 (show E - channelEnergy μ k = root (z / n) - e by rw [eq,jt]))
    rw [mul_div_cancel₀ _ nj.ne'] at y
    exact shells_injective μ _ (y.1.trans (shells_atom z zp).symm)
  intro eq
  have t : E - channelEnergy μ k = root (z / n) - e :=
    (congrArg (fun ν => spinOrbitGap ν k) eq).trans (spinOrbit_point hk zp zq).1
  linarith only [t,jt]

end Zitter.BoundElectron
