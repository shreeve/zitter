/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCriticalRadius

/-!
# An opposite-parity pair cannot reach zero binding together
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem Pair.point_flux (h : Pair k e (point z) F G) (p : 0 < z) (u : z < 1)
    (hr : 0 < r) : flux k e (point z) (fun _ => z) F G r = 0 := by
  have v := (point_field p u).toElectric
  let A := flux k e (point z) (fun _ => z) F G
  have c : ContinuousOn A (Ioi 0) :=
    (h.cont_free v).add (h.cont.mul continuousOn_const)
  have d (x : ℝ) (hx : 0 < x) : HasDerivWithinAt A 0 (Ici x) x := h.fix v hx
  refine tendsto_nhds_unique tendsto_const_nhds ((h.flux_left v).congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT hr] with a ha
  have i : Icc a r ⊆ Ioi 0 := fun _ j => ha.1.trans_le j.1
  have j := right_segment (G := fun _ => 0) ha.2 (c.mono i)
    (fun _ hx => d _ (ha.1.trans_le hx.1)) (fun _ _ => le_rfl)
  have w := right_segment (G := fun _ => -0) ha.2 (c.neg.mono i)
    (fun _ hx => (d _ (ha.1.trans_le hx.1)).neg) (fun _ _ => (neg_zero : -(0 : ℝ) = 0).ge)
  exact le_antisymm j (neg_le_neg_iff.mp w)

theorem Pair.point_rim (h : Pair k (1 - z / r) (point z) F G) (p : 0 < z) (u : z < 1)
    (hk : 1 ≤ k) (hr : 0 < r) (w : F r = n * π) : target (-k) (n + 1) r < G r := by
  have t := h.point_flux p u hr
  rw [flux_turn _ _ _ _ _ h.pos,w,show 2 * ((n : ℝ) * π) = 0 + n * (2 * π) by ring,
    sin_add_nat_mul_two_pi,sin_zero,mul_zero,add_zero,phaseField,point,neg_div,
    show 2 * ((n : ℝ) * π) = 0 + n * (2 * π) by ring,sin_add_nat_mul_two_pi,
    cos_add_nat_mul_two_pi,sin_zero,cos_zero] at t
  have j : response k F G r = 0 := by
    exact (mul_eq_zero.mp (show z * response k F G r = 0 from by
      linarith only [t])).resolve_left p.ne'
  have b : π ≤ relative k F G r := by
    by_contra! l
    exact j.not_lt ((relative_sign h.pos F G r).mpr (sin_pos_of_pos_of_lt_pi (h.ahead hr) l))
  have d := arctan_strictMono (div_lt_div_of_pos_right (show k - 1 / 2 < k by linarith only) hr)
  rw [target_minus hk]
  rw [relative,w] at b
  push_cast
  linarith only [d,b]

theorem critical_parity (p : 0 < z) (u : z < 1) (hk : 1 ≤ k) (n : ℕ) :
    critical z (-k) (n + 1) < critical z k n := by
  obtain ⟨hr,i⟩ := critical_spec p u (.inr hk) n
  have a : -k ≤ -1 ∨ 1 ≤ -k := .inl (by linarith only [hk])
  rw [critical_lt p u a hr]
  rw [target_plus hk] at i
  have e := sub_le_self 1 (div_pos p hr).le
  have v := point_field p u
  unfold rim at *
  exact Pair.point_rim ⟨by linarith only [hk],v.trial_spec (.inr hk) e,v.trial_spec a e⟩
    p u hk hr i

end Zitter.BoundElectron.Parity
