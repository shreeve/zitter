/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCountOffset

/-!
# A bounded variation certificate for positional inference
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z γ : ℝ} {V W : ℝ → ℝ} {a : Orbital}

/-- Restrict the tests by an explicit budget on downward variation. -/
def CumulativeWeight (m z : ℝ) (W : ℝ → ℝ) : Prop :=
  MagneticWeight m (weightCap (root z)) W ∧
  ∃ U : ℝ → ℝ, ContinuousOn U (Ioi 0) ∧ (∀ r, 0 < r → U r ∈ Icc 0 (countAllowance z)) ∧
    MonotoneOn U (Ioi 0) ∧ MonotoneOn (fun r => W r + U r) (Ioi 0)

theorem count_caps (p : 0 < z) (q : z < 1) :
    2 ≤ weightCap (root z) ∧ 0 ≤ countAllowance z ∧
      weightCap (root z) + 2 * countAllowance z = 4 / root z - 2 := by
  have h := (one_le_div (root_pos p q)).mpr (root_lt_one p q).le
  unfold weightCap countAllowance
  exact ⟨by linarith, by linarith, by ring⟩

theorem flat_cumulative (m : ℝ) (p : 0 < z) (q : z < 1) :
    CumulativeWeight m z (fun _ => 2) := by
  have i := count_caps p q
  exact ⟨flat_weight _ i.1, fun _ => 0, continuousOn_const,
    fun _ _ => ⟨le_rfl, i.2.1⟩, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩

theorem no_excess (m z : ℝ) :
    ¬CumulativeWeight m z (fun _ => weightCap (root z) + 1) :=
  fun h => overweight _ _ h.1

theorem increasing_right {F : ℝ → ℝ} (c : ContinuousOn F (Ioi 0))
    (d : ∀ r, 0 < r → ∃ x, HasDerivWithinAt F x (Ici r) r ∧ 0 ≤ x) :
    MonotoneOn F (Ioi 0) := by
  intro s hs t _ i
  have p : Icc s t ⊆ Ioi 0 := fun _ h => (mem_Ioi.mp hs).trans_le h.1
  have j (r : ℝ) (hr : r ∈ Ico s t) :
      HasDerivWithinAt F (derivWithin F (Ici r) r) (Ici r) r ∧
      0 ≤ derivWithin F (Ici r) r := by
    obtain ⟨x, dx, hx⟩ := d r (p (Ico_subset_Icc_self hr))
    rw [dx.derivWithin (uniqueDiffWithinAt_Ici r)]
    exact ⟨dx, hx⟩
  exact image_le_of_deriv_right_le_deriv_boundary (f := fun _ => F s)
    continuousOn_const (fun r _ => (hasDerivAt_const r (F s)).hasDerivWithinAt)
    (B := F) le_rfl (c.mono p) (fun r hr => (j r hr).1)
    (fun r hr => (j r hr).2) (right_mem_Icc.mpr i)

theorem Fits.cumulative (f : Fits m z V a) :
    CumulativeWeight m z (countWeight m V a) := by
  have h := root_pos f.charge f.subcritical
  have j : ContinuousOn (countOffset z a) (Ioi 0) := fun r hr =>
    (continuousAt_const.mul (continuousAt_const.mul
      (f.radial.ratio_deriv hr (f.pos _ hr)).continuousAt)).continuousWithinAt
  have k := div_pos f.charge h
  refine ⟨f.exact_weight h f.floor, countOffset z a, j, ?_, ?_,
    increasing_right (f.count_cont.add j) (fun _ hr => f.count_increase hr)⟩
  · intro r hr
    have b := (div_le_iff₀ (f.pos _ hr)).mpr (f.lower _ hr).2
    have t : z / root z * ratio z = 1 / root z - 1 := by
      rw [div_mul_eq_mul_div, ratio_left f.charge f.subcritical, sub_div, div_self h.ne']
    exact ⟨mul_nonneg (by norm_num)
      (mul_nonneg k.le (f.angle_interior hr).1.le), mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left b k.le).trans_eq t) (by norm_num)⟩
  intro r hr s hs u
  have v := f.radial.component_monotone f.regular f.source f.concave f.pos f.energy f.bound
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v hr hs u) k.le) (by norm_num)

end Zitter.BoundElectron
