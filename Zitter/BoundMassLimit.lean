/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMassRatio

/-!
# Continuity of the two radial amplitudes in the mass
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n z r R M : ℝ} {V : ℝ → ℝ} {a b : Orbital}

theorem Fits.log_deriv (f : Fits m z V a) (hr : 0 < r) :
    HasDerivAt (fun s => log (a.P s)) (1 / r - (m + a.E - V r) * (a.Q r / a.P r)) r := by
  refine ((f.radial.upper r hr).log (f.pos r hr).ne').congr_deriv ?_
  have := f.pos r hr
  field_simp

theorem Fits.log_distance (f : Fits m z V a) (g : Fits n z V b)
    (u : m ≤ M) (v : n ≤ M) (hr : 0 < r) (h : r ≤ R) (i : 1 ≤ R) :
    |log (b.P r) - log (a.P r)| ≤
      ((2 * M * R + z) * (2 * exp (2 * M * z * R) ^ 2) + 2) * |n - m| * |r - 1| := by
  let K := 2 * exp (2 * M * z * R) ^ 2
  let D := fun s => (m + a.E - V s) * (a.Q s / a.P s - b.Q s / b.P s) +
    ((m - n) + (a.E - b.E)) * (b.Q s / b.P s)
  have l (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun x => log (b.P x) - log (a.P x)) (D s) s := by
    refine ((g.log_deriv hs).fun_sub (f.log_deriv hs)).congr_deriv ?_
    unfold D
    ring
  have k (s : ℝ) (hs : s ∈ Ioc 0 R) : ‖D s‖ ≤ ((2 * M * R + z) * K + 2) * |n - m| := by
    have p := f.mass
    have t := hs.1
    have w := f.bounds s t
    have y : 0 < m + a.E - V s := by linarith only [p, f.energy, w.2]
    have j : (m + a.E - V s) * s ≤ 2 * M * R + z := by
      linarith only [(div_le_iff₀ t).mp w.1,
        mul_le_mul (by linarith [f.bound] : m + a.E ≤ 2 * M) hs.2 t.le (by linarith)]
    have x : |(m - n) + (a.E - b.E)| ≤ 2 * |n - m| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_sub_comm m, abs_sub_comm a.E]
      linarith only [f.mass_lipschitz g]
    have q : |b.Q s / b.P s| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (g.components s t).1 (g.pos s t).le)]
      exact (div_le_one (g.pos s t)).mpr (g.components s t).2.le
    unfold D
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos y, abs_sub_comm, abs_mul, add_mul]
    refine add_le_add ?_ ((mul_le_of_le_one_right (abs_nonneg _) q).trans x)
    refine (mul_le_mul_of_nonneg_left (f.ratio_distance g u v t hs.2) y.le).trans ?_
    have e := mul_le_mul_of_nonneg_right j
      (by unfold K; positivity : 0 ≤ K * |n - m|)
    unfold K at e ⊢
    linarith only [e]
  have d := (convex_Ioc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (hs : s ∈ Ioc 0 R) => (l s hs.1).hasDerivWithinAt) k
    (show (1 : ℝ) ∈ Ioc 0 R from ⟨one_pos, i⟩)
    (show r ∈ Ioc 0 R from ⟨hr, h⟩)
  simpa only [K, g.scale, f.scale, sub_self, sub_zero, Real.norm_eq_abs] using d

theorem mass_continuity {U B : ℝ → ℝ} (hm : 0 < m) (c : Continuous B) (e : B m = 0)
    (h : ∀ n, 0 < n → n ≤ m + 1 → |U n - U m| ≤ B n) : ContinuousAt U m := by
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have t := c.tendsto m
  rw [e] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [lt_mem_nhds hm, gt_mem_nhds (lt_add_one m)] with n hn ne
  rw [Real.dist_eq]
  exact h n hn (mem_Iio.mp ne).le

/-- Pointwise in positive radius. The normalization is fixed at one, and
continuity of the eigenfunctions is a conclusion. -/
theorem orbital_continuity (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) (hr : 0 < r) :
    ContinuousAt (fun n => (orbital μ n).E) m ∧
    ContinuousAt (fun n => (orbital μ n).P r) m ∧
    ContinuousAt (fun n => (orbital μ n).Q r) m := by
  let R := max 1 r
  let z := μ.real univ
  let K := 2 * exp (2 * (m + 1) * z * R) ^ 2
  have a := orbital_spec μ hm hz hu
  have y : ContinuousAt (fun n => (orbital μ n).Q r / (orbital μ n).P r) m :=
    mass_continuity (B := fun n => K * |n - m| * r) hm (by fun_prop) (by simp)
      (fun _ hn i => a.ratio_distance (orbital_spec μ hn hz hu)
        (lt_add_one m).le i hr (le_max_right _ _))
  have u : ContinuousAt (fun n => log ((orbital μ n).P r)) m :=
    mass_continuity (B := fun n => ((2 * (m + 1) * R + z) * K + 2) * |n - m| * |r - 1|)
      hm (by fun_prop) (by simp) (fun _ hn i => a.log_distance (orbital_spec μ hn hz hu)
        (lt_add_one m).le i hr (le_max_right _ _) (le_max_left _ _))
  have p : ContinuousAt (fun n => (orbital μ n).P r) m := by
    refine ContinuousAt.congr (Real.continuous_exp.continuousAt.comp u) ?_
    filter_upwards [lt_mem_nhds hm] with n hn using exp_log ((orbital_spec μ hn hz hu).pos r hr)
  refine ⟨mass_continuity (B := fun n => |n - m|) hm (by fun_prop) (by simp)
    (fun _ hn _ => a.mass_lipschitz (orbital_spec μ hn hz hu)), p, (y.mul p).congr ?_⟩
  filter_upwards [lt_mem_nhds hm] with n hn
  exact div_mul_cancel₀ _ ((orbital_spec μ hn hz hu).pos r hr).ne'

end Zitter.BoundElectron
