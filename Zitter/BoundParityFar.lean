/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityOrder

/-!
# The phase of a decaying wave at infinity
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

def edge (e : ℝ) := arccos e / 2

theorem edge_bounds (h : e ∈ Ico (0 : ℝ) 1) : edge e ∈ Ioc (0 : ℝ) (π / 4) :=
  ⟨half_pos (arccos_pos.mpr h.2),by
    unfold edge
    linarith only [arccos_le_pi_div_two.mpr h.1]⟩

theorem edge_cos (h : e ∈ Ico (0 : ℝ) 1) : cos (2 * edge e) = e := by
  rw [edge,mul_div_cancel₀ _ two_ne_zero,cos_arccos (by linarith only [h.1]) h.2.le]

theorem edge_strict (h : e ∈ Ico (0 : ℝ) 1) (u : E ∈ Ico (0 : ℝ) 1) (i : e < E) :
    edge E < edge e :=
  div_lt_div_of_pos_right (strictAntiOn_arccos ⟨by linarith only [h.1],h.2.le⟩
    ⟨by linarith only [u.1],u.2.le⟩ i) two_pos

theorem flow_error (v : Electric z V Z) (k e : ℝ) (p : 0 < c) :
    ∀ᶠ r in atTop, ∀ x, |phaseField k e V r x - (e - cos (2 * x))| < c := by
  have y := (v.vanish.abs.add ((tendsto_const_nhds (x := k)).div_atTop tendsto_id).abs)
  simp only [abs_zero,zero_add] at y
  filter_upwards [y.eventually (gt_mem_nhds p)] with r hr
  intro x
  rw [phaseField, show e - V r - cos (2*x) + k / r * sin (2*x) - (e - cos (2*x)) =
    -V r + k / r * sin (2*x) by ring]
  refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hr)
  rw [abs_neg,abs_mul]
  exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) _

theorem phase_cos_order (i : x ∈ Icc (0 : ℝ) (π / 2)) (j : y ∈ Icc (0 : ℝ) (π / 2))
    (l : x ≤ y) : cos (2*y) ≤ cos (2*x) :=
  cos_le_cos_of_nonneg_of_le_pi (by linarith only [i.1]) (by linarith only [j.2,pi_pos])
    (by linarith only [l])

theorem edge_lower (v : Electric z V Z)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k e V r (F r)) r)
    (t : ∀ᶠ r in atTop, F r ∈ Icc 0 (π / 2)) (p : x < e) :
    ∀ᶠ r in atTop, x < cos (2 * F r) := by
  let c := (e - x) / 2
  have q : 0 < c := half_pos (sub_pos.mpr p)
  obtain ⟨R,h⟩ := eventually_atTop.1 (((eventually_gt_atTop 0).and t).and (flow_error v k e q))
  filter_upwards [eventually_ge_atTop R] with r hr
  have rp := (h r hr).1.1
  by_contra! b
  have j (s : ℝ) (i : r ≤ s) (y : ℝ) (w : y ∈ Icc (0 : ℝ) (π / 2)) (a : F r ≤ y) :
      c ≤ phaseField k e V s y := by
    have l := (abs_lt.mp ((h s (hr.trans i)).2 y)).1
    unfold c at *
    linarith only [l,b,phase_cos_order (h r hr).1.2 w a]
  have u (s : ℝ) (i : r ≤ s) := (phase_up rp i d (fun _ hx =>
    q.le.trans (j _ hx.1 _ (h _ hr).1.2 le_rfl))).1 le_rfl
  have l := log_right (F := fun s => -F s) q rp (fun _ hx => (d _ hx).neg)
    (fun s i => neg_le_neg (j s i _ (h s (hr.trans i)).1.2 (u s i)))
  obtain ⟨s,i,o⟩ := (t.and (l.eventually (eventually_lt_atBot (-(π / 2))))).exists
  exact o.not_ge (neg_le_neg i.2)

theorem edge_upper (v : Electric z V Z)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k e V r (F r)) r)
    (t : ∀ᶠ r in atTop, F r ∈ Icc 0 (π / 2)) (p : e < x) :
    ∀ᶠ r in atTop, cos (2 * F r) < x := by
  let c := (x - e) / 2
  have q : 0 < c := half_pos (sub_pos.mpr p)
  obtain ⟨R,h⟩ := eventually_atTop.1 (((eventually_gt_atTop 0).and t).and (flow_error v k e q))
  filter_upwards [eventually_ge_atTop R] with r hr
  have rp := (h r hr).1.1
  by_contra! b
  have j (s : ℝ) (i : r ≤ s) (y : ℝ) (w : y ∈ Icc (0 : ℝ) (π / 2)) (a : y ≤ F r) :
      phaseField k e V s y ≤ -c := by
    have l := (abs_lt.mp ((h s (hr.trans i)).2 y)).2
    unfold c at *
    linarith only [l,b,phase_cos_order w (h r hr).1.2 a]
  have u (s : ℝ) (i : r ≤ s) := (phase_down rp i d (fun _ hx =>
    (j _ hx.1 _ (h _ hr).1.2 le_rfl).trans (neg_nonpos.mpr q.le))).1 le_rfl
  have l := log_right q rp d (fun s i => j s i _ (h s (hr.trans i)).1.2 (u s i))
  obtain ⟨s,i,o⟩ := (t.and (l.eventually (eventually_lt_atBot 0))).exists
  exact o.not_ge i.1

theorem edge_limit (v : Electric z V Z)
    (d : ∀ r, 0 < r → HasDerivAt F (phaseField k e V r (F r)) r)
    (t : ∀ᶠ r in atTop, F r ∈ Icc 0 (π / 2)) :
    Tendsto F atTop (𝓝 (edge e)) := by
  have y : Tendsto (fun r => cos (2 * F r)) atTop (𝓝 e) :=
    tendsto_order.mpr ⟨fun _ h => edge_lower v d t h,fun _ h => edge_upper v d t h⟩
  apply ((continuous_arccos.continuousAt.tendsto.comp y).div_const 2).congr'
  filter_upwards [t] with r hr
  dsimp only [Function.comp_apply]
  rw [arccos_cos (by linarith only [hr.1]) (by linarith only [hr.2,pi_pos]),
    mul_div_cancel_left₀ _ two_ne_zero]

end Zitter.BoundElectron.Parity
