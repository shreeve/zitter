/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapCrossing
import Zitter.GapPhase

/-!
# A sharper slope bound at the Euclidean mass crossing

For t in [0, u] the mass is at least √u. The map
z ↦ z/(t+z²) decreases in this range. The tangent to t u/(t+u)
at u/2 then gives a polynomial majorant for the flux derivative.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

private theorem tangent {m t z : ℝ} (hp : 0 < m) (hz : m ≤ z) (ht : 0 ≤ t)
    (ht' : t ≤ m ^ 2) : t * z * m / (t + z ^ 2) ≤ (m ^ 2 + 4 * t) / 9 := by
  have hz' := hp.trans_le hz
  have pp : 0 < t + m ^ 2 := by positivity
  have pm : 0 < t + z ^ 2 := by positivity
  calc
    _ ≤ t * m ^ 2 / (t + m ^ 2) := by
      rw [div_le_div_iff₀ pm pp]
      have he : 0 ≤ t * m * (z - m) * (m * z - t) :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hz)) (by nlinarith)
      linarith
    _ ≤ _ := by
      rw [div_le_div_iff₀ pp (by norm_num)]
      nlinarith [sq_nonneg (2 * t - m ^ 2)]

variable {M P : ℝ → ℝ} {a L B u k : ℝ}

/-- The slope w at a crossing is between 0 and a/3. -/
theorem LadderGap.crossing_slope (h : LadderGap (fun _ => a) L B M P)
    (ha : 0 < a) (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : u ∈ Ioc 0 L) (he : M u ^ 2 = u) :
    -P u / (u * M u) ∈ Icc 0 (a / 3) := by
  have ho := h.order (fun _ _ => ha.le) hm
  have hc := Ioc_subset_Icc_self hu
  have hp := hu.1
  have hs := hm u hc
  refine ⟨div_nonneg (neg_nonneg.mpr (ho.1 u hc)) (by positivity), ?_⟩
  let H (t : ℝ) := P t * M u + a * (u * t + 2 * t ^ 2) / 9
  let F (t : ℝ) := -a * t * M t / (t + M t ^ 2) * M u + a * ((u + 4 * t) / 9)
  have sub : Icc 0 u ⊆ Icc 0 L := Icc_subset_Icc_right hu.2
  have im : Ioo 0 u ⊆ Ioo 0 L := Ioo_subset_Ioo_right hu.2
  have hh : MonotoneOn H (Icc 0 u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := F) (convex_Icc _ _)
    · exact ((h.flux.mono sub).mul continuousOn_const).add (by fun_prop)
    · rw [interior_Icc]
      intro t ht
      have idt := hasDerivAt_id' t
      have hd := (((idt.const_mul u).add ((idt.fun_pow 2).const_mul 2)).const_mul a).div_const 9
      apply HasDerivAt.hasDerivWithinAt
      refine (((h.dp t (im ht)).mul_const (M u)).add hd).congr_deriv ?_
      dsimp [F]
      ring
    · rw [interior_Icc]
      intro t ht
      have hz := ho.2 (Ioo_subset_Icc_self (im ht)) hc ht.2.le
      have e := tangent hs hz ht.1.le (ht.2.le.trans_eq he.symm)
      rw [he] at e
      have eq : F t = a * ((u + 4 * t) / 9 - t * M t * M u / (t + M t ^ 2)) := by unfold F; ring
      exact eq.symm ▸ mul_nonneg ha.le (sub_nonneg.mpr e)
  have e := hh ⟨le_rfl, hp.le⟩ ⟨hp.le, le_rfl⟩ hp.le
  dsimp [H] at e
  rw [h.ir] at e
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hs
  linarith only [e, congrArg (a * u * ·) he]

theorem gapPhase_start {w : ℝ} (hk : 0 < k) (hw : w ≤ 13 / 150) :
    gapPhase k w ≤ 121 / 50 := by
  have he : 0 < 1 / 2 - w := by linarith
  have hl : (w - 1 / 2) / k = -(k / (1 / 2 - w))⁻¹ := by rw [inv_div]; ring
  unfold gapPhase
  rw [hl, arctan_neg, arctan_inv_of_pos (by positivity), div_le_iff₀ hk]
  have h := arctan_le_self (by positivity : 0 ≤ k / (1 / 2 - w))
  have hu : k / (1 / 2 - w) ≤ 121 / 50 * k := by
    rw [div_le_iff₀ he]
    nlinarith
  linarith

end Zitter.MassScale
