/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarNeighborhood

/-!
# Global stationary sheets with a nonzero initial field

The source turns a small inward slope back before either potential
can reach zero. This allows different masses with the same value,
first derivatives and second derivatives of the spinor.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 6 → ℝ
variable {m q s t w : ℝ}

private theorem perturbed_floor {f g a : ℝ → ℝ}
    (hs : s ∈ Icc (-t) t) (p : |g 0| ≤ 1 / 8192)
    (d : ∀ x ∈ Icc (-t) t, HasDerivAt f (g x) x)
    (r : ∀ x ∈ Icc (-t) t, HasDerivAt g (a x) x)
    (pos : ∀ x ∈ Icc (-t) t, 0 ≤ a x)
    (near : ∀ x ∈ Icc (-t) t, |x| ≤ 1 / 2048 → 1 / 2 ≤ f x ∧ 1 / 4 ≤ a x) :
    0 < f s ∧ (0 ≤ s → -1 * f s ≤ g s) ∧ (s ≤ 0 → g s ≤ 1 * f s) := by
  have ht : 0 ≤ t := by linarith [hs.1,hs.2]
  have z : 0 ∈ Icc (-t) t := ⟨neg_nonpos.mpr ht,ht⟩
  have h := planar_increasing r pos
  have l : 1 / 2 ≤ f s := by
    by_cases hi : |s| ≤ 1 / 2048
    · exact (near s hs hi).1
    have hδ : 1 / 2048 ≤ t := (lt_of_not_ge hi).le.trans (abs_le.mpr hs)
    have incl := Icc_subset_Icc (neg_le_neg hδ) hδ
    have m : MonotoneOn (fun x => g x - x / 4) (Icc (-(1 / 2048)) (1 / 2048)) :=
      planar_increasing (g := fun x => a x - 1 / 4)
        (fun x hx => (r x (incl hx)).sub ((hasDerivAt_id' x).div_const 4))
        (fun x hx => sub_nonneg.mpr (near x (incl hx) (abs_le.mpr hx)).2)
    have l : -(1 / 2048 : ℝ) ∈ Icc (-(1 / 2048)) (1 / 2048) := by constructor <;> norm_num
    have i : (0:ℝ) ∈ Icc (-(1 / 2048)) (1 / 2048) := by constructor <;> norm_num
    have j : (1 / 2048 : ℝ) ∈ Icc (-(1 / 2048)) (1 / 2048) := by constructor <;> norm_num
    by_cases a₀ : 1 / 2048 ≤ s
    · have v : 0 ≤ g (1 / 2048) := by linarith [m i j i.2,(abs_le.mp p).1]
      have sub := Icc_subset_Icc (incl j).1 hs.2
      have mf := planar_increasing (fun x hx => d x (sub hx))
        (fun x hx => v.trans (h (incl j) (sub hx) hx.1))
      exact (near _ (incl j) (abs_le.mpr j)).1.trans
        (mf (left_mem_Icc.mpr a₀) (right_mem_Icc.mpr a₀) a₀)
    · have a₁ : s ≤ -(1 / 2048) := by
        by_contra! e
        exact hi (abs_le.mpr ⟨e.le,le_of_not_ge a₀⟩)
      have v : g (-(1 / 2048)) ≤ 0 := by linarith [m l i i.1,(abs_le.mp p).2]
      have sub := Icc_subset_Icc hs.1 (incl l).2
      have mf : AntitoneOn f (Icc s (-(1 / 2048))) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (fun x hx => (d x (sub hx)).continuousAt.continuousWithinAt)
          (fun x hx => (d x (sub (interior_subset hx))).hasDerivWithinAt)
          (fun x hx => (h (sub (interior_subset hx)) (incl l) (interior_subset hx).2).trans v)
      exact (near _ (incl l) (abs_le.mpr l)).1.trans
        (mf (left_mem_Icc.mpr a₁) (right_mem_Icc.mpr a₁) a₁)
  exact ⟨by linarith, fun i => by linarith [h z hs i,(abs_le.mp p).1],
    fun i => by linarith [h hs z i,(abs_le.mp p).2]⟩

/-- A box of initial data with independent mass, charge and field
slope. All solutions furnished here exist globally, including the
ones with a small nonzero magnetic field at the center. -/
theorem planar_perturbed_global (hm : m ∈ Icc (1 : ℝ) 2)
    (hq : |q| ∈ Icc (1 : ℝ) 2) (hw : |w| ≤ 1 / 8192) :
    ∃ u : ℝ → State, u 0 = planarSeed m w ∧ ContDiff ℝ 2 u ∧
      ∀ y, HasDerivAt u (planarSystem m q (u y)) y := by
  have i : 0 < m := by linarith [hm.1]
  apply planar_global_control i.le zero_le_one i (show 0 < m+1 by positivity)
  intro u t e d y hy
  have bound {x} (hx : x ∈ Icc (-t) t) (b : |x| ≤ 1 / 2048) :=
    near_planar_seed hm hq.2 hw e d hx b
  have sq {r : ℝ} (a : |r - 1| ≤ 1 / 2) : 1 / 4 ≤ q^2 * r^2 := by
    have hr : 1 / 4 ≤ r^2 := by nlinarith [(abs_le.mp a).1]
    have hq' : 1 ≤ q^2 := by nlinarith [hq.1, sq_abs q]
    exact hr.trans (le_mul_of_one_le_left (sq_nonneg _) hq')
  have p : |u 0 4| ≤ 1 / 8192 := by rw [e]; exact hw
  have l : |u 0 5| ≤ 1 / 8192 := by rw [e]; exact (abs_neg w).le.trans hw
  have h := perturbed_floor (g := fun x => u x 4) hy p
    (fun x hx => (planar_components (d x hx)).2.2.1)
    (fun x hx => (planar_components (d x hx)).2.2.2.2.1)
    (fun _ _ => by positivity) (fun x hx b => by
      have v : |u x 2 - m| ≤ 1 / 2 := bound hx b 2
      exact ⟨by linarith [(abs_le.mp v).1,hm.1],sq (bound hx b 1)⟩)
  have k := perturbed_floor (g := fun x => u x 5) hy l
    (fun x hx => (planar_components (d x hx)).2.2.2.1)
    (fun x hx => (planar_components (d x hx)).2.2.2.2.2)
    (fun _ _ => by positivity) (fun x hx b => by
      have v : |u x 3 - (m+1)| ≤ 1 / 2 := bound hx b 3
      exact ⟨by linarith [(abs_le.mp v).1,hm.1],sq (bound hx b 0)⟩)
  exact ⟨h.1,k.1,fun r => ⟨h.2.1 r,k.2.1 r⟩,fun r => ⟨h.2.2 r,k.2.2 r⟩⟩
end Zitter.SelfField
