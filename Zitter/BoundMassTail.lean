/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMassLimit

/-!
# Uniform tail control for the mass derivative
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n z r M R : ℝ} {V : ℝ → ℝ} {a b : Orbital}

theorem Fits.upper_line (f : Fits m z V a) (h : 1 ≤ r) : a.P r ≤ r := by
  have d (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun x => a.P x / x) (-((m + a.E - V s) * a.Q s) / s) s := by
    refine ((f.radial.upper _ hs).fun_div (hasDerivAt_id' s) hs.ne').congr_deriv ?_
    field_simp
    ring
  have k := downstream one_pos d (fun s hs => by
    have p := one_pos.trans_le hs
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg
      (by linarith [f.mass, f.energy, (f.bounds s p).2]) (f.lower _ p).1)) p.le)
  have j := k (mem_Ici.mpr le_rfl) h h
  dsimp only at j
  rw [f.scale, div_self one_ne_zero] at j
  exact (div_le_one (one_pos.trans_le h)).mp j

theorem Fits.uniform_amplitude (f : Fits m z V a) (hr : 0 < r) (u : m ≤ M)
    (i : 1 ≤ R) (k : 2 + z ≤ R * (m - a.E)) :
    a.P r ≤ (2 * exp (2 * M * z) + 4 * R ^ 2) / (r + 1) := by
  apply (le_div_iff₀ (by positivity : 0 < r + 1)).mpr
  rcases le_total r 1 with h|h
  · have l := f.inward u hr h
    rw [mul_one, f.scale, mul_one] at l
    linarith only [mul_le_mul l (by linarith : r + 1 ≤ 2) (by positivity)
      (exp_pos _).le, sq_nonneg R]
  have p := one_pos.trans_le i
  rcases le_total r R with j|j
  · have l := mul_le_mul ((f.upper_line h).trans j) (by linarith : r + 1 ≤ 2 * R)
      (by positivity) p.le
    linarith only [l, exp_pos (2 * M * z), sq_nonneg R]
  have w := f.radial.right_comparison f.above f.bounds f.pos
    (fun _ hs => (f.lower _ hs).1) p k f.bound (mem_Ici.mpr le_rfl) j j
  have l := mul_le_mul_of_nonneg_left
    (show a.P R + a.Q R ≤ 2 * R by linarith [(f.components R p).2, f.upper_line i]) p.le
  linarith only [w, l, exp_pos (2 * M * z), mul_nonneg hr.le (f.lower _ hr).1,
    mul_le_mul_of_nonneg_left h (f.pos r hr).le]

theorem mass_domination (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧ ∀ᶠ n in 𝓝 m, ∀ r, 0 < r →
      ‖mixed (orbital μ m) (orbital μ n) r‖ ≤ B r ∧
      ‖scalar (orbital μ m) (orbital μ n) r‖ ≤ B r := by
  let z := μ.real univ
  let δ := (m - (orbital μ m).E) / 2
  have f := orbital_spec μ hm hz hu
  have p : 0 < δ := half_pos (sub_pos.mpr f.bound)
  let R := max 1 ((2 + z) / δ)
  have a := le_max_left (1 : ℝ) ((2 + z) / δ)
  have b : 0 < R := one_pos.trans_le a
  have k : 2 + z ≤ R * δ := (div_le_iff₀ p).mp (le_max_right _ _)
  have w := (orbital_continuity μ hm hz hu one_pos).1
  have e : ∀ᶠ n in 𝓝 m, δ < n - (orbital μ n).E :=
    (continuousAt_id.sub w).eventually (lt_mem_nhds (by
      change δ < m - (orbital μ m).E
      unfold δ
      linarith [f.bound]))
  let C := 2 * exp (2 * (m + 1) * z) + 4 * R ^ 2
  have i := integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
    (by norm_num : -(1 : ℝ) < 0)
  refine ⟨_, i.integrable.const_mul (2 * C ^ 2), ?_⟩
  filter_upwards [e, lt_mem_nhds hm, gt_mem_nhds (lt_add_one m)] with n hn hp hn'
  have g := orbital_spec μ hp hz hu
  intro r hr
  have u : (orbital μ m).P r ≤ C / (r + 1) := f.uniform_amplitude hr (lt_add_one m).le a
    (k.trans (mul_le_mul_of_nonneg_left (by unfold δ; linarith [f.bound]) b.le))
  have v : (orbital μ n).P r ≤ C / (r + 1) := g.uniform_amplitude hr (mem_Iio.mp hn').le a
    (k.trans (mul_le_mul_of_nonneg_left hn.le b.le))
  have y := f.mixed_bounds g hr
  have t : mixed (orbital μ m) (orbital μ n) r ≤ 2 * C ^ 2 * (r + 1) ^ (-2 : ℝ) := by
    have h := mul_le_mul u v (g.pos _ hr).le ((f.pos _ hr).le.trans u)
    rw [rpow_neg (by positivity), rpow_two]
    linarith only [y.2.2.2, h, show C / (r + 1) * (C / (r + 1)) =
      C ^ 2 * ((r + 1) ^ 2)⁻¹ by rw [← inv_pow]; ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos y.1, abs_of_pos
    ((mul_pos (root_pos hz hu) y.1).trans_le y.2.1)]
  exact ⟨t, y.2.2.1.trans t⟩

end Zitter.BoundElectron
