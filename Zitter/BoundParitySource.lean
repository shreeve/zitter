/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityCharge

/-!
# The two possible signs of the change in enclosed charge
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

theorem inside_rises (h : μ ≠ singleShell (μ.real univ) 0) :
    ∃ a b, 0 < a ∧ a ≤ b ∧ inside μ a < inside μ b := by
  obtain ⟨x,hx,p⟩ : ∃ x ∈ μ.support, x ≠ 0 := by
    by_contra! k
    apply h
    apply single_eq_of_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx using k x hx
  obtain ⟨a,ha,i⟩ := exists_between (pos_iff_ne_zero.mpr p)
  obtain ⟨b,j⟩ := exists_gt x
  have e := (Measure.mem_support_iff_forall x).mp hx _ (Ioc_mem_nhds i j)
  have v : 0 < μ.real (Ioc a b) :=
    ENNReal.toReal_pos e.ne' (measure_ne_top _ _)
  have s := i.trans j
  refine ⟨a,b,ha,s.le,?_⟩
  rw [inside,inside,Real.toNNReal_coe,Real.toNNReal_coe]
  have w := measureReal_sdiff (μ := μ) (Iic_subset_Iic.mpr s.le) measurableSet_Iic
  rw [show Iic b \ Iic a = Ioc a b by ext; simp] at w
  exact sub_pos.mp (w ▸ v)

theorem inside_cloud (h : μ {0} = 0) (p : 0 < μ.real univ) :
    ∃ a b, 0 < a ∧ a ≤ b ∧ inside μ a < inside μ b := by
  apply inside_rises
  intro v
  have i : singleShell (μ.real univ) 0 {0} = 0 :=
    (congrArg (fun ν : Measure ℝ≥0 => ν {0}) v).symm.trans h
  simp [singleShell] at i
  simp [i,Measure.real] at p

theorem gauss_shield (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (z : ℝ) (hr : 0 < r) :
    HasDerivWithinAt (shield z μ) ((z - inside μ r) / r ^ 2) (Ici r) r := by
  have i := (hasDerivAt_const r (-z)).div (hasDerivAt_id' r) hr.ne'
  refine (i.hasDerivWithinAt.sub (gauss μ hr)).congr_deriv ?_
  ring

/-- Data for an attractive electrostatic field. -/
structure Electric (z : ℝ) (V Z : ℝ → ℝ) : Prop where
  pos : 0 < z
  subcritical : z < 1
  cont : ContinuousOn V (Ioi 0)
  box : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0
  field : ∀ r, 0 < r → Z r ∈ Icc 0 z
  gauss : ∀ r, 0 < r → HasDerivWithinAt V (Z r / r ^ 2) (Ici r) r
  phase : ∀ k, k ≤ -1 ∨ 1 ≤ k → PhaseSource k V

/-- A residual Coulomb tail guarantees infinitely many bound states.
Most comparisons below only require the weaker Electric hypotheses. -/
structure Ion (z : ℝ) (V Z : ℝ → ℝ) : Prop extends Electric z V Z where
  tail : ∃ y : ℝ, 0 < y ∧ ∀ x, 1 ≤ x → y ≤ effective V x

theorem charge_field (p : 0 < μ.real univ) (u : μ.real univ < 1) :
    Ion (μ.real univ) (shells μ) (inside μ) := by
  have v := spherical_source μ
  exact ⟨⟨p,u,potential_continuous v.2,shells_above_point μ,
    fun _ _ => ⟨measureReal_nonneg,inside_le μ _⟩,fun _ hr => gauss μ hr,
    fun k _ => v.1.phase k⟩,_,positive_charge μ p,
    fun _ hx => v.1.charge (mem_Ioi.mpr one_pos) (one_pos.trans_le hx) hx⟩

theorem cloud_field (h : μ {0} = 0) (p : μ.real univ < z) (u : z < 1) :
    Ion z (shield z μ) (fun r => z - inside μ r) := by
  have b := shielded h p u
  exact ⟨⟨b.pos,u,b.cont,b.box,fun r _ =>
    ⟨sub_nonneg.mpr ((inside_le μ r).trans p.le), sub_le_self _ measureReal_nonneg⟩,
    fun _ hr => gauss_shield μ z hr,fun _ hk => b.phase hk⟩,_,b.tail,
    fun _ hx => (b.law _ (one_pos.trans_le hx)).1⟩

theorem Electric.vanish (h : Electric z V Z) : Tendsto V atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x := -z)).div_atTop tendsto_id) tendsto_const_nhds
    (by filter_upwards [eventually_gt_atTop 0] with r hr using (h.box r hr).1)
    (by filter_upwards [eventually_gt_atTop 0] with r hr using (h.box r hr).2)

theorem Ion.zero (z : ℝ) (Z : ℝ → ℝ) : ¬ Ion z (fun _ => 0) Z := by
  intro h
  obtain ⟨x,p,t⟩ := h.tail
  exact p.not_ge (by simpa [effective] using t 1 le_rfl)

end Zitter.BoundElectron.Parity
