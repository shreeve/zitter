/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaDensity

/-!
# Threshold normalizability from the power of the tail
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


variable {B C : ℝ → ℝ → ℝ} {n m i j : ℕ}


theorem EdgeShot.finite (f : EdgeShot k n V F) (i : 2 * power k < -1) :
    IntegrableOn (density (large k F) (small k F)) (Ioi 0) := by
  obtain ⟨a,q,y⟩ := exists_between i
  obtain ⟨R,t⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (f.below q))
  have p := (t _ le_rfl).1
  have b := f.regular (f.decay (by linarith only [i]))
  rw [← Ioc_union_Ioi_eq_Ioi p.le]
  apply (f.channel.core_int b R).union
  have c : ContinuousOn (density (large k F) (small k F)) (Ioi R) :=
    fun _ hx => (f.channel.density_step (p.trans hx)).continuousAt.continuousWithinAt
  apply (integrableOn_Ioi_rpow_of_lt y p).integrable.mono'
    (c.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ density (large k F) (small k F) x by
    rw [polar_density]; positivity)]
  exact (t _ (mem_Ioi.mp hx).le).2

theorem EdgeShot.infinite (f : EdgeShot k n V F) (i : -1 < 2 * power k) :
    ¬ IntegrableOn (density (large k F) (small k F)) (Ioi 0) := by
  intro h
  obtain ⟨R,t⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (f.above i))
  have p := (t _ le_rfl).1
  have q := h.mono_set (Ioi_subset_Ioi p.le)
  have j : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioi R) := by
    have c : ContinuousOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioi R) := by
      intro r hr
      exact (continuousAt_id.rpow_const (Or.inl (p.trans hr).ne')).continuousWithinAt
    apply q.integrable.mono' (c.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (p.trans (mem_Ioi.mp hx)).le _)]
    exact (t _ (mem_Ioi.mp hx).le).2
  exact lt_irrefl _ ((integrableOn_Ioi_rpow_iff p).mp j)

theorem EdgeShot.no_atomic (f : EdgeShot k n V F) (i : -1 < 2 * power k)
    (h : Channel k 1 1 V P Q) {l : ℕ} {flip : Bool} :
    ¬ AtomicWave (partialWave l flip P Q) := by
  intro w
  have y := (partial_atomic _ _).mp w
  obtain ⟨c,q,d⟩ := f.simple h (h.from_atomic y)
  have b : IntegrableOn (density P Q) (Ioi 0) := Integrable.of_integral_ne_zero y.1.ne'
  apply f.infinite i
  apply (b.integrable.div_const (c ^ 2)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [density,density,(d r hr).1,(d r hr).2]
  field_simp

end Zitter.BoundElectron.Parity
