/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSpinOrbit

/-!
# Inferring the reference charge from one member of the doublet
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Channel.change_source {W : ℝ → ℝ}
    (h : Channel k 1 E V P Q) (v : EqOn V W (Ioi 0)) :
    Channel k 1 E W P Q := by
  refine ⟨h.index, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← v hr]
    exact h.upper r hr
  rw [← v hr]
  exact h.lower r hr

theorem circular_point_energy (hn : 1 ≤ n) (hz : 0 < z) (hu : z < 1) :
    channelEnergy (singleShell z 0) (-n) = root (z / n) := by
  have j := single_total hz.le 0
  have np := zero_lt_one.trans_le hn
  have p := div_pos hz np
  have q := (div_lt_one np).mpr (hu.trans_le hn)
  obtain ⟨l,a,P,Q,h,b,_⟩ := channel_minimum (singleShell z 0)
    (k := -n) (Or.inl (by linarith)) (by rwa [j]) (by rwa [j])
  have w := shells_above_point (singleShell z 0)
  rw [j] at w
  have i := h.circular_floor b (by linarith only [a.1]) p q (by
    rw [mul_div_cancel₀ _ np.ne']; exact w)
  obtain ⟨f,u,_⟩ := circular_state hn one_pos p q
  rw [mul_div_cancel₀ _ np.ne',one_mul] at f
  rw [one_mul] at i
  exact le_antisymm (l.2 ⟨by linarith only [root_pos p q],_,_,
    f.change_source (shells_atom z hz).symm,u⟩) i

/-- A charge inferred within the point model from a single binding energy.
The factor n is minus the Dirac angular index. -/
def circularCharge (n E : ℝ) := n * root E

theorem circularCharge_point (hn : 1 ≤ n) (hz : 0 < z) (hu : z < 1) :
    circularCharge n (channelEnergy (singleShell z 0) (-n)) = z := by
  have np := zero_lt_one.trans_le hn
  rw [circularCharge,circular_point_energy hn hz hu,
    root_involution (div_pos hz np) ((div_lt_one np).mpr (hu.trans_le hn)),
    mul_div_cancel₀ _ np.ne']

theorem circular_charge (hn : 1 ≤ n) (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    let E := channelEnergy μ (-n)
    let q := circularCharge n E
    q ∈ Ioc 0 (μ.real univ) ∧ E = root (q / n) ∧
    (q = μ.real univ ↔ μ = singleShell (μ.real univ) 0) := by
  intro E q
  let z := μ.real univ
  have j := single_total hz.le 0
  have np := zero_lt_one.trans_le hn
  have p := div_pos hz np
  have t := (div_lt_one np).mpr (hu.trans_le hn)
  have a : E ∈ Ioo (0 : ℝ) 1 :=
    (channel_minimum μ (k := -n) (Or.inl (by linarith)) hz hu).2.1
  have b := channel_order (μ := singleShell z 0) (ν := μ)
    (k := -n) (Or.inl (by linarith)) (by rwa [j]) (by rwa [j]) hz hu
      (fun r hr => (shells_atom z hz hr).le.trans (shells_above_point μ r hr).1)
  rw [circular_point_energy hn hz hu] at b
  have g := root_pos a.1 a.2
  have v : 0 < q := mul_pos np g
  have l : root E ≤ z / n := by
    have c : root (z / n) ≤ E := b.1
    nlinarith only [root_sq p t,root_sq a.1 a.2, pow_le_pow_left₀ (root_pos p t).le c 2,
      g,p]
  have e : E = root (q / n) := by
    unfold q circularCharge
    rw [mul_div_cancel_left₀ _ np.ne',root_involution a.1 a.2]
  refine ⟨⟨v, by unfold q circularCharge; rw [mul_comm]; exact (le_div_iff₀ np).mp l⟩,e,?_,?_⟩
  · intro i
    rw [i] at e
    exact (b.2.mp e.symm).symm
  intro i
  have r : E = root (z / n) := (b.2.mpr i.symm).symm
  unfold q circularCharge
  rw [r,root_involution p t,mul_div_cancel₀ _ np.ne']

end Zitter.BoundElectron
