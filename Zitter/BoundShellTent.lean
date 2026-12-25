/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRipplePair

/-!
# A neutral combination of three charged shells
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped unitInterval

variable {a b c d t z Z q k r ρ x y : ℝ} {U V W H F G : ℝ → ℝ}

/-- A tent in inverse radius. Its height and location are fixed by
the endpoints and the amplitude ρ. -/
def shellTent (ρ a b r : ℝ) :=
  ρ * max 0 (min (1 / a - 1 / r) (1 / r - 1 / b))

theorem shellTent_nonneg (p : 0 < ρ) (a b r : ℝ) : 0 ≤ shellTent ρ a b r :=
  mul_nonneg p.le (le_max_left _ _)

theorem shellTent_support (p : 0 < ρ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    0 < shellTent ρ a b r ↔ r ∈ Ioo a b := by
  rw [shellTent,mul_pos_iff_of_pos_left p,lt_max_iff,lt_min_iff,sub_pos,sub_pos,
    one_div_lt_one_div hr ha,one_div_lt_one_div hb hr]
  simp [mem_Ioo]

theorem shellTent_bound (p : 0 < ρ) (hb : 0 < b) (a : ℝ) :
    FieldChange ρ (shellTent ρ a b) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    rw [abs_of_nonneg (shellTent_nonneg p a b r),shellTent,← mul_one_div ρ r]
    exact mul_le_mul_of_nonneg_left (max_le (by positivity)
      (min_le_of_right_le (sub_le_self _ (by positivity)))) p.le
  · intro r s hr rs
    have i := one_div_le_one_div_of_le hr rs
    let t := fun x : ℝ => max 0 (min (1 / a - x) (x - 1 / b))
    have d (x y : ℝ) : t x ≤ t y + |x - y| := by
      have w := le_max_right (0 : ℝ) (min (1 / a - y) (y - 1 / b))
      have n := le_max_left (0 : ℝ) (min (1 / a - y) (y - 1 / b))
      unfold t
      rw [max_le_iff]
      refine ⟨add_nonneg n (abs_nonneg _),?_⟩
      have j := add_le_add_left w |x - y|
      refine le_trans ?_ j
      rw [← min_add_add_right]
      exact le_min (min_le_of_left_le (by linarith only [neg_le_abs (x-y)]))
        (min_le_of_right_le (by linarith only [le_abs_self (x-y)]))
    rw [shellTent,shellTent,← mul_sub,abs_mul,abs_of_pos p]
    apply mul_le_mul_of_nonneg_left _ p.le
    have j := d (1/r) (1/s)
    have k := d (1/s) (1/r)
    rw [abs_sub_comm] at k
    rw [abs_of_nonneg (sub_nonneg.mpr i)] at j k
    change |t (1/r) - t (1/s)| ≤ _
    exact abs_le.mpr ⟨by linarith only [k],by linarith only [j]⟩
  unfold shellTent
  fun_prop (disch := exact fun _ hr => (mem_Ioi.mp hr).ne')

theorem shellTent_lobe (p : 0 < ρ) (ha : 0 < a) (i : a < b) :
    Lobe ρ a b (shellTent ρ a b) := by
  have hb := ha.trans i
  obtain ⟨r,h,j⟩ := exists_between i
  exact ⟨shellTent_bound p hb a,ha,fun _ _ => shellTent_nonneg p _ _ _,
    fun _ hr => (shellTent_support p ha hb hr).mp,
    ⟨_,ha.trans h,(shellTent_support p ha hb (ha.trans h)).mpr ⟨h,j⟩⟩⟩

end Zitter.BoundElectron
