/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPath

/-!
# Gluing the initial value solutions over the positive ray
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {z a b r s m E : ℝ} {V u v : ℝ → ℝ}

theorem path_unique (ha : 0 < a) (hs : s ∈ Ioo a b) (hz : 0 < z) (hu : z < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (du : ∀ r ∈ Ioo a b, HasDerivAt u (shot m E z V r (u r)) r)
    (dv : ∀ r ∈ Ioo a b, HasDerivAt v (shot m E z V r (v r)) r)
    (e : u s = v s) : EqOn u v (Ioo a b) := by
  let K : ℝ≥0 := ⟨2 * (|m| + |E| + z / a) + 2 / a, by positivity⟩
  have l (r : ℝ) (hr : r ∈ Ioo a b) : LipschitzWith K (shot m E z V r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    exact shot_lipschitz m E ha hr.1.le hz hu (w r (ha.trans hr.1)) x y
  exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
    (fun r hr => (l r hr).lipschitzOnWith) hs
    (fun r hr => ⟨du r hr, mem_univ _⟩) (fun r hr => ⟨dv r hr, mem_univ _⟩) e

theorem path_global (m E : ℝ) (hs : 0 < s) (hz : 0 < z) (hu : z < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) (c : ContinuousOn V (Ioi 0)) (x : ℝ) :
    ∃ f : ℝ → ℝ, f s = x ∧ ∀ r, 0 < r → HasDerivAt f (shot m E z V r (f r)) r := by
  let A := fun t => min s t / 2
  let B := fun t => max s t + 1
  have pos (t : ℝ) (ht : 0 < t) : 0 < A t := by unfold A; positivity
  have s' (t : ℝ) (_ : 0 < t) : s ∈ Ioo (A t) (B t) := by
    unfold A B
    exact ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
  have t' (t : ℝ) (ht : 0 < t) : t ∈ Ioo (A t) (B t) := by
    unfold A B
    exact ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  choose! f ini de using fun t ht => finite_path m E (pos t ht) (s' t ht) hz hu w c x
  let g := fun r => f r r
  refine ⟨g, ini s hs, ?_⟩
  intro r hr
  have ne : g =ᶠ[𝓝 r] f r := by
    filter_upwards [isOpen_Ioo.mem_nhds (t' r hr)] with t ht
    have pt := (pos r hr).trans ht.1
    let l := max (A t) (A r)
    let u := min (B t) (B r)
    have l' : 0 < l := (pos t pt).trans_le (le_max_left _ _)
    have a : Ioo l u ⊆ Ioo (A t) (B t) := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have b : Ioo l u ⊆ Ioo (A r) (B r) := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
    have j : s ∈ Ioo l u := ⟨max_lt (s' t pt).1 (s' r hr).1, lt_min (s' t pt).2 (s' r hr).2⟩
    exact path_unique l' j hz hu w (fun _ h => de _ pt _ (a h)) (fun _ h => de _ hr _ (b h))
      ((ini t pt).trans (ini r hr).symm)
      ⟨max_lt (t' t pt).1 ht.1, lt_min (t' t pt).2 ht.2⟩
  exact (de r hr r (t' r hr)).congr_of_eventuallyEq ne

/-- Equal values at just one interior radius suffice. -/
theorem ray_path_unique (hs : 0 < s) (hz : 0 < z) (hu : z < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (du : ∀ r, 0 < r → HasDerivAt u (shot m E z V r (u r)) r)
    (dv : ∀ r, 0 < r → HasDerivAt v (shot m E z V r (v r)) r)
    (e : u s = v s) (hr : 0 < r) : u r = v r := by
  have pt : 0 < min s r / 2 := by positivity
  have i : s ∈ Ioo (min s r / 2) (max s r + 1) :=
    ⟨by linarith [min_le_left s r], by linarith [le_max_left s r]⟩
  exact path_unique pt i hz hu w (fun _ h => du _ (pt.trans h.1))
    (fun _ h => dv _ (pt.trans h.1)) e
    ⟨by linarith [min_le_right s r], by linarith [le_max_right s r]⟩

end Zitter.BoundElectron
