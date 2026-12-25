/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaFlux

/-!
# Simultaneous criticality is impossible for adjacent angular channels
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem separated_parity (hk : 1 ≤ k) (v : Electric z V Z) (m : AntitoneOn Z (Ioi 0))
    (w : ∃ r s, 0 < r ∧ r ≤ s ∧ Z s < Z r)
    (f : EdgeShot k n V F) (g : EdgeShot (-k) (n + 1) V G) : False := by
  have h : Pair k 1 V F G := ⟨one_pos.trans_le hk,f.toShot,g.toShot⟩
  have j : MonotoneOn (fun x => -1 * Z x) (Ioi 0) := by simpa using m.neg
  have p (r : ℝ) (hr : 0 < r) : response k F G r < 0 := by
    apply h.trapped _ hr
    filter_upwards [eventually_gt_atTop 0,(edge_left_shift hk f g).eventually
      (gt_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num))] with x hx i
    exact sub_neg.mp (neg_of_mul_neg_right (mem_Iio.mp i) hx.le)
  obtain ⟨r,s,hr,i,l⟩ := w
  have b := (h.change v j hr i (fun _ hx => (p _ (hr.trans_le hx.1)).le)).2
    (fun _ hx => p _ (hr.trans_le hx.1)) (by simpa using l)
  have c := h.sign v j hr (fun _ hx => (p _ hx.1).le)
  apply (b.trans_le c).not_ge
  have t := (edge_flux hk v f g).const_mul (-1)
  rw [mul_zero] at t
  apply le_of_tendsto t
  filter_upwards [eventually_ge_atTop s] with x hx using
    (h.change v j (hr.trans_le i) hx (fun _ hy => (p _ ((hr.trans_le i).trans_le hy.1)).le)).1

theorem separated_spin (hk : 1 ≤ k) (v : Electric z V Z) (m : ∀ x, 0 < x → 0 < Z x)
    (f : EdgeShot k n V F) (g : EdgeShot (-(k + 1)) n V G) : False := by
  have h : SpinPair k 1 V F G := ⟨hk,⟨zero_le_one,le_rfl⟩,f.toShot,g.toShot⟩
  have t := g.scaled.sub f.scaled
  have p : 0 < freeScale (-(k + 1)) - freeScale k := by
    rw [freeScale,freeScale,neg_neg,max_eq_right (by linarith only [hk]),
      max_eq_left (by linarith only [hk])]
    linarith only [hk]
  obtain ⟨r,i⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (t.eventually (lt_mem_nhds p)))
  have u (x : ℝ) (hx : r ≤ x) : 0 < G x - F x := by
    obtain ⟨a,b⟩ := i x hx
    rw [← mul_sub,sub_sub_sub_cancel_right] at b
    exact pos_of_mul_pos_right b a.le
  have hr := (i r le_rfl).1
  have a := h.sign v hr (u r le_rfl).le (fun _ hx => (h.below v hx.1).le)
  obtain ⟨_,_,a₁,d₁,_⟩ := g.regular (g.decay (by
    rw [minus_power (by linarith only [hk])]
    linarith only [hk]))
  obtain ⟨_,_,p₁,q₁,_⟩ := f.regular (f.decay (by rw [plus_power hk]; linarith only [hk]))
  have l : Tendsto (spin k 1 V F G) atTop (𝓝 0) := by
    have y := v.vanish.const_sub (1 + 1)
    simpa [spin,spinForm,factor,area] using!
      (y.mul ((a₁.mul q₁).sub (d₁.mul p₁))).add
        (((a₁.const_mul (2 * k + 1)).mul p₁).div_atTop tendsto_id)
  have d (x : ℝ) (hx : r ≤ x) :
      0 < -(Z x / x ^ 2) * area (large (-(k + 1)) G) (small (-(k + 1)) G)
        (large k F) (small k F) x := by
    have j := (i _ hx).1
    rw [polar_area,← neg_sub (G x) (F x),sin_neg]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos (m _ j) (sq_pos_of_pos j)))
      (mul_neg_of_pos_of_neg (radiusProduct_pos _ _ _ _)
        (neg_lt_zero.mpr (sin_pos_of_pos_of_lt_pi (u _ hx) (h.below v j))))
  have b := flat_after (spin_continuous g.channel f.channel v)
    (fun _ hx => spin_step g.channel f.channel v hx) l hr a (fun _ hx => (d _ hx).le)
  exact (d r le_rfl).not_ge b

end Zitter.BoundElectron.Parity
