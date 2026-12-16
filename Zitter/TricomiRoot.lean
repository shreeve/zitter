/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TricomiEquation

/-!
# The scalar equation for the ultraviolet limit

Two contiguous shifts of the decaying solution of Kummer's
equation are enough. The proof uses their integral expressions
and derives both differential identities from the moment relation.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {w : ℝ}

/-- p = (2√10 - 3)/4, so (1 - p)(p + 5/2) = 9/16. -/
def screenIndex : ℝ := (2 * √10 - 3) / 4

/-- First lowering of the Tricomi parameter at fixed b = 2p + 5/2.
The common normalization Γ(p) has no effect on zeros. -/
def screenG (w : ℝ) :=
  (w - (screenIndex + 2.5)) * tricomi screenIndex (screenIndex + 1.5) w +
    w * tricomi (screenIndex + 1) (screenIndex + 1.5) w

/-- Second lowering, the scalar equation selecting the limiting cutoff. -/
def screenB (w : ℝ) :=
  (w - 4.5) * screenG w - 0.5625 * tricomi screenIndex (screenIndex + 1.5) w

theorem screen_index :
    0 < screenIndex ∧ screenIndex < 1 ∧ (1 - screenIndex) * (screenIndex + 2.5) = 0.5625 := by
  unfold screenIndex
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Real.sqrt_nonneg (10 : ℝ)]
  · nlinarith
  · linear_combination -h / 4

theorem screen_g_pos (hw : 4.5 ≤ w) : 0 < screenG w := by
  obtain ⟨h1, h2, _⟩ := screen_index
  have h3 : 0 < w := by linarith
  exact add_pos (mul_pos (by linarith) (tricomi_pos h1 (by linarith) h3))
    (mul_pos h3 (tricomi_pos (by linarith) (by linarith) h3))

theorem screen_g_deriv (hw : 0 < w) :
    HasDerivAt screenG
      (((1 - screenIndex) * screenG w +
        0.5625 * tricomi screenIndex (screenIndex + 1.5) w) / w) w := by
  let p := screenIndex
  have hp : 0 < p := screen_index.1
  have hq : 0 ≤ p + 1.5 := by linarith
  have h1 := tricomi_deriv hp hq hw
  have h2 := tricomi_deriv (show 0 < p + 1 by linarith) hq hw
  have he := tricomi_equation hp hq hw
  have hh := screen_index.2.2
  have hi := hasDerivAt_id' w
  refine ((((hi.sub_const (p + 2.5)).fun_mul h1).add (hi.fun_mul h2))).congr_deriv ?_
  unfold screenG
  unfold p at *
  field_simp
  linear_combination w * he + tricomi screenIndex (screenIndex + 1.5) w * hh

theorem screen_b_deriv (hw : 0 < w) :
    HasDerivAt screenB
      (((2 - screenIndex) * screenB w + 2.25 ^ 2 * screenG w) / w) w := by
  have h1 := screen_g_deriv hw
  have h2 := tricomi_deriv screen_index.1
    (show 0 ≤ screenIndex + 1.5 by linarith [screen_index.1]) hw
  refine ((((hasDerivAt_id' w).sub_const 4.5).fun_mul h1).sub
    (h2.const_mul 0.5625)).congr_deriv ?_
  unfold screenB screenG
  field_simp
  ring

theorem screen_b_large (hw : 6 ≤ w) : (w - 6) * screenG w < screenB w := by
  have h1 : 0 < w := by linarith
  obtain ⟨hp, hq, _⟩ := screen_index
  have h2 : 0 ≤ screenIndex + 1.5 := by linarith
  have h3 := tricomi_pos hp h2 h1
  have h4 := tricomi_pos (by linarith : 0 < screenIndex + 1) h2 h1
  have h5 : tricomi screenIndex (screenIndex + 1.5) w < screenG w := by
    unfold screenG
    linarith [mul_pos h1 h4, mul_lt_mul_of_pos_right
      (show 1 < w - (screenIndex + 2.5) by linarith) h3]
  unfold screenB
  linarith

theorem screen_b_order :
    StrictMonoOn (fun w : ℝ => w ^ (screenIndex - 2) * screenB w) (Ici 4.5) := by
  have hd (w : ℝ) (hw : w ∈ Ici 4.5) :
      HasDerivAt (fun t : ℝ => t ^ (screenIndex - 2) * screenB t)
        (w ^ (screenIndex - 2) * (2.25 ^ 2 * screenG w) / w) w := by
    have hp : 0 < w := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4.5) hw
    have he := (hasDerivAt_id' w).rpow_const (p := screenIndex - 2) (Or.inl hp.ne')
    refine (he.fun_mul (screen_b_deriv hp)).congr_deriv ?_
    rw [Real.rpow_sub_one hp.ne']
    field_simp
    ring
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun w =>
    w ^ (screenIndex - 2) * (2.25 ^ 2 * screenG w) / w) (convex_Ici _)
  · exact fun w hw => (hd w hw).continuousAt.continuousWithinAt
  · exact fun w hw => (hd w (interior_subset hw)).hasDerivWithinAt
  · intro w hw
    have hh : 4.5 ≤ w := interior_subset hw
    have h1 := screen_g_pos hh
    have h2 : 0 < w := by linarith
    positivity

/-- The limiting boundary equation has exactly one zero above 4.5.
The proof uses a sign change followed by a positive integrating factor. -/
theorem screen_b_root : ∃! d : ℝ, 4.5 ≤ d ∧ screenB d = 0 := by
  have lo : screenB 4.5 < 0 := by
    have h := tricomi_pos screen_index.1
      (show 0 ≤ screenIndex + 1.5 by linarith [screen_index.1])
      (by norm_num : (0 : ℝ) < 4.5)
    unfold screenB
    linarith
  have hi : 0 < screenB 6 := by simpa using screen_b_large (w := 6) le_rfl
  have hc : ContinuousOn screenB (Icc 4.5 6) := fun w hw =>
    (screen_b_deriv (by linarith [hw.1] : 0 < w)).continuousAt.continuousWithinAt
  obtain ⟨d, hd, he⟩ := intermediate_value_Icc (by norm_num) hc (show (0 : ℝ) ∈
    Icc (screenB 4.5) (screenB 6) from ⟨lo.le, hi.le⟩)
  refine ⟨d, ⟨hd.1, he⟩, ?_⟩
  rintro t ⟨ht, hx⟩
  exact screen_b_order.injOn ht hd.1 (by simp [hx, he])

end Zitter.MassScale
