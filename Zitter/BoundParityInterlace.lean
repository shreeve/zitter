/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityChain

/-!
# At equal radial count, the negative index has the lower energy
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {n : ℕ}

theorem same_no_tie (hk : 0 < k) (f : Mode k n e V F) (g : Mode (-k) n e V G) : False := by
  have h : Pair k e V F G := ⟨hk,f.toShot,g.toShot⟩
  have t : Tendsto (relative k F G) atTop (𝓝 0) := by
    simpa using! (g.far.sub f.far).sub (tilt_limit k)
  have a := (continuous_sin.tendsto _).comp (g.far.add f.far)
  rw [show edge e + n * π + (edge e + n * π) = 2 * edge e + n * (2 * π) by ring,
    sin_add_nat_mul_two_pi] at a
  obtain ⟨R,q⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    ((a.eventually (lt_mem_nhds (edge_sin f.energy))).and (t.eventually (gt_mem_nhds pi_pos))))
  have u := (q _ le_rfl).1
  apply (neg_lt_zero.mpr (h.ahead u)).not_ge
  apply from_right u (H := fun r => -relative k F G r) (by simpa using! t.neg)
    (fun _ hr => (h.relative_step hr).neg)
  intro x hx
  obtain ⟨hr,l,j⟩ := q x hx
  apply neg_nonpos.mpr
  exact add_nonneg (mul_nonneg (mul_pos two_pos l).le (div_nonneg
      (sin_pos_of_pos_of_lt_pi (h.ahead hr) j).le (cos_arctan_pos _).le))
    (div_nonneg hk.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem same_order (v : Ion z V Z) (hk : 1 ≤ k) (n : ℕ) :
    energyAt (-k) V n < energyAt k V n := by
  obtain ⟨F,f⟩ := v.mode (.inr hk) n
  obtain ⟨G,g⟩ := v.mode (.inl (neg_le_neg hk)) n
  have p := one_pos.trans_le hk
  refine lt_of_le_of_ne ?_ (fun a => same_no_tie p f (a ▸ g))
  by_contra! i
  obtain ⟨H,l⟩ := v.launch g.index ⟨f.energy.1,f.energy.2.le⟩
  have h : Pair k (energyAt k V n) V F H := ⟨p,f.toShot,l⟩
  have t := le_of_tendsto_of_tendsto f.far g.far (by
    filter_upwards [eventually_gt_atTop 0] with r hr
    have b := (arctan_pos.mpr (div_pos p hr)).trans (sub_pos.mp (h.ahead hr))
    exact (sub_pos.mp b).le.trans (l.order g.toShot i.le hr))
  exact (edge_strict f.energy g.energy i).not_ge (le_of_add_le_add_right t)

/-- At fixed total angular momentum the two spectra strictly interlace
for any positive nucleus with charge away from the origin. -/
theorem interlace (p : 0 < μ.real univ) (u : μ.real univ < 1)
    (w : μ ≠ singleShell (μ.real univ) 0) (hk : 1 ≤ k) (n : ℕ) :
    energyAt (-k) (shells μ) n < energyAt k (shells μ) n ∧
    energyAt k (shells μ) n < energyAt (-k) (shells μ) (n + 1) :=
  ⟨same_order (charge_field p u) hk n,extended_order p u w hk n⟩

end Zitter.BoundElectron.Parity
