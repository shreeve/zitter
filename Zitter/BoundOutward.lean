/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundOneProbe

/-!
# Strict outward shift at every positive radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open Metric

variable {m E a r R : ℝ} {P Q V : ℝ → ℝ}

/-- At equal or weaker binding, equality of the local scalar densities
at even a single radius would identify the reference potential. -/
theorem Radial.strict_balance (h : Radial m E V P Q) (d : Regular P Q)
    (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (he : m * root a ≤ E) (hE : E < m)
    (ne : ¬ EqOn V (point a) (Ioi 0)) (hr : 0 < r) :
    root a * density P Q r < balance P Q r := by
  rcases he.eq_or_lt with w|w
  · rw [← w] at h
    have b := h.shell_bounds d v p hm ha hu hr
    exact b.2.2.1.lt_of_ne (mt (b.2.2.2.2.trans (h.ratio_at_iff d v p hm ha hu hr)).mp ne)
  · obtain ⟨hl, u, e⟩ := matched_spec ((mul_pos hm (root_pos ha hu)).trans w) hE
    rw [e] at h w
    exact (mul_lt_mul_of_pos_right ((mul_lt_mul_iff_right₀ hm).mp w)
      (density_positive (p r hr) Q)).trans_le (h.shell_bounds d v p hm hl u hr).2.2.1

/-- The likelihood ratio of shell probabilities is strictly increasing.
The subtraction of c permits comparison at any relative normalization. -/
theorem Radial.strict_ratio (h : Radial m E V P Q) (d : Regular P Q)
    (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (he : m * root a ≤ E) (hE : E < m)
    (ne : ¬ EqOn V (point a) (Ioi 0)) (c : ℝ) :
    let U := density (ground m a) (small m a)
    StrictMonoOn (fun r => (density P Q r - c * U r) / U r) (Ioi 0) := by
  let U := density (ground m a) (small m a)
  let D := fun r => density P Q r - c * U r
  let X := fun r => 2 * (balance P Q r - root a * density P Q r) / r +
    2 * m * (a * density P Q r - flow P Q r)
  have pos (r : ℝ) (hr : 0 < r) : 0 < U r := density_positive (ground_pos m a hr) _
  have j (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun x => D x / U x) (X r / U r) r := by
    have w := pos r hr
    have b : HasDerivAt D ((2 * root a / r - 2 * m * a) * D r + X r) r :=
      h.score_equation ha hu c hr
    refine (b.fun_div (reference_deriv m ha hu hr) w.ne').congr_deriv ?_
    change ((_ * U r - D r * (_ * U r)) / U r ^ 2) = _
    field_simp
    ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun r => X r / U r)
    (convex_Ioi _) (fun r hr => (j r hr).continuousAt.continuousWithinAt)
    (fun r hr => (j r (interior_subset hr)).hasDerivWithinAt) ?_
  intro r rr
  have hr : 0 < r := interior_subset rr
  have t := h.compare_ratio d v p hm ha hu he hE hr
  have b : 0 ≤ a * density P Q r - flow P Q r :=
    sub_nonneg.mpr (component_bounds ha hu (p r hr) t.1 t.2).2.1
  have k := sub_pos.mpr (h.strict_balance d v p hm ha hu he hE ne hr)
  exact div_pos (by unfold X; positivity) (pos r hr)

/-- An integrable strictly positive function has a positive integral over
any open, nonempty radial interval. -/
theorem positive_open {f : ℝ → ℝ} {s : Set ℝ} (i : IntegrableOn f s)
    (a : IsOpen s) (b : s.Nonempty) (p : ∀ r ∈ s, 0 < f r) : 0 < ∫ r in s, f r := by
  have t : 0 ≤ᵐ[volume.restrict s] f := by
    filter_upwards [ae_restrict_mem a.measurableSet] with r hr using (p r hr).le
  apply (integral_pos_iff_support_of_nonneg_ae t i).mpr
  refine lt_of_lt_of_le ?_ (measure_mono (s := s) ?_)
  · rw [Measure.restrict_apply a.measurableSet, inter_self]
    exact a.measure_pos _ b
  · exact fun r hr => (p r hr).ne'

theorem less_inside {U D : ℝ → ℝ} (hr : 0 < R) (p : ∀ r, 0 < r → 0 < U r)
    (i : IntegrableOn D (Ioi 0)) (z : (∫ r in Ioi (0 : ℝ), D r) = 0)
    (t : StrictMonoOn (fun r => D r / U r) (Ioi 0)) :
    (∫ r in Ioo 0 R, D r) < 0 := by
  rcases le_total (D R) 0 with q|q
  · have y : IntegrableOn (-D) (Ioo 0 R) := i.neg.mono_set (fun _ h => h.1)
    have l := positive_open y isOpen_Ioo (nonempty_Ioo.mpr hr) fun r h => by
      have ht : D r / U r < D R / U R := t h.1 hr h.2
      have n := ht.trans_le (div_nonpos_of_nonpos_of_nonneg q (p R hr).le)
      rw [div_lt_iff₀ (p r h.1), zero_mul] at n
      exact neg_pos.mpr n
    simpa only [Pi.neg_apply, integral_neg, neg_pos] using l
  · have j : IntegrableOn D (Ioi R) := i.mono_set (Ioi_subset_Ioi hr.le)
    have a := positive_open j isOpen_Ioi nonempty_Ioi fun r h => by
      have h' : 0 < r := hr.trans h
      have ht : D R / U R < D r / U r := t hr h' h
      have n := lt_of_le_of_lt (div_nonneg q (p R hr).le) ht
      rw [lt_div_iff₀ (p r h'), zero_mul] at n
      exact n
    have eq := integral_add_compl (μ := volume.restrict (Ioi (0 : ℝ))) (s := Iic R)
      measurableSet_Iic i
    rw [Measure.restrict_restrict measurableSet_Iic, compl_Iic,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm (Iic R), Ioi_inter_Iic,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi hr.le), integral_Ioc_eq_integral_Ioo, z] at eq
    linarith

end Zitter.BoundElectron
