/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityLaunch

/-!
# Energy orders the regular phases, including at the singular end
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

theorem shifted_slope (f : Channel k 1 e V A D) (g : Channel k 1 E W P Q) (hr : 0 < r) :
    HasDerivAt (area A D P Q) (((E - W r) - (e - V r)) * dot A D P Q r) r := by
  refine (((f.upper r hr).mul (g.lower r hr)).sub
    ((f.lower r hr).mul (g.upper r hr))).congr_deriv ?_
  unfold dot
  ring

theorem same_slope (f : Channel k 1 e V A D) (g : Channel k 1 E V P Q) (hr : 0 < r) :
    HasDerivAt (area A D P Q) ((E - e) * dot A D P Q r) r := by
  simpa only [sub_sub_sub_cancel_right] using shifted_slope f g hr

theorem polar_dot (k u : ℝ) (F G : ℝ → ℝ) (r : ℝ) :
    dot (large k F) (small k F) (large u G) (small u G) r =
      exp (logLength k F r) * exp (logLength u G r) * cos (G r - F r) := by
  unfold dot large small
  rw [cos_sub]
  ring

theorem polar_area (k u : ℝ) (F G : ℝ → ℝ) (r : ℝ) :
    area (large k F) (small k F) (large u G) (small u G) r =
      exp (logLength k F r) * exp (logLength u G r) * sin (G r - F r) := by
  unfold area large small
  rw [sin_sub]
  ring

theorem Shot.local_order (h : Shot k e V F) (g : Shot k E W G)
    (i : ∀ x ∈ Ioc 0 r, e - V x ≤ E - W x) (hr : 0 < r) :
    F r ≤ G r := by
  obtain ⟨c,_,l,p⟩ := h.origin
  obtain ⟨b,_,m,q⟩ := g.origin
  obtain ⟨s,j,u⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (p.and q)
  have t (x : ℝ) (hx : x ∈ Ioc 0 s) : G x - F x ∈ Ioo (-(π / 2)) (π / 2) := by
    obtain ⟨a,y⟩ := u hx
    obtain ⟨a₁,a₂⟩ := abs_le.mp a
    obtain ⟨y₁,y₂⟩ := abs_le.mp y
    constructor <;> linarith only [a₁,a₂,y₁,y₂,l,m]
  let a := min r s
  have v : 0 < a := lt_min hr j
  have ar : a ≤ r := min_le_left _ _
  have w : a ≤ s := min_le_right _ _
  have z : 0 ≤ area (large k F) (small k F) (large k G) (small k G) a := by
    apply from_left v _ (fun _ hx => shifted_slope h.channel g.channel hx)
    · intro x hx xa
      rw [polar_dot]
      exact mul_nonneg (sub_nonneg.mpr (i x ⟨hx,xa.trans ar⟩)) (mul_nonneg (by positivity)
        (cos_pos_of_mem_Ioo (t x ⟨hx,xa.trans w⟩)).le)
    simpa using! (h.leftP.mul g.leftQ).sub (h.leftQ.mul g.leftP)
  rw [polar_area] at z
  have y : F a ≤ G a := by
    by_contra! b
    have b₀ := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr b)
      (by linarith only [(t a ⟨v,w⟩).1,pi_pos])
    exact z.not_gt (mul_neg_of_pos_of_neg (by positivity) b₀)
  have o := scalar_barrier (F := fun x => F x - G x) (K := 2 + 2 * |k| / a) v ar
    (fun x hx => (h.step x hx).sub (g.step x hx)) (fun x hx => by
      have d := (abs_le.mp (phase_lip k E v hx.1 W (F x) (G x))).2
      unfold phaseField at *
      linarith only [d,i x ⟨v.trans_le hx.1,hx.2⟩])
  exact sub_nonpos.mp (o.1 (sub_nonpos.mpr y))

theorem Shot.order (h : Shot k e V F) (g : Shot k E V G) (i : e ≤ E) (hr : 0 < r) :
    F r ≤ G r := h.local_order g (fun _ _ => sub_le_sub_right i _) hr

theorem Shot.before (h : Shot k e V F) (g : Shot k E V G) (i : e < E) (hr : 0 < r) :
    F r < G r := by
  refine (h.order g i.le hr).lt_of_ne ?_
  intro l
  have j : IsLocalMin (fun x => G x - F x) r := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact (sub_eq_zero.mpr l.symm).le.trans (sub_nonneg.mpr (h.order g i.le hx))
  have w := j.hasDerivAt_eq_zero ((g.step r hr).sub (h.step r hr))
  rw [l,phaseField,phaseField] at w
  linarith only [w,i]

end Zitter.BoundElectron.Parity
