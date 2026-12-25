/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticWeight

/-!
# Every admissible average is an upper bound on the spin splitting
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m M B z : ℝ} {W A V : ℝ → ℝ} {a : Orbital}

def countFlux (a : Orbital) (A : ℝ → ℝ) (r : ℝ) :=
  (4 / 3) * (A r * density a.P a.Q r)

def countResidual (a : Orbital) (W : ℝ → ℝ) (r : ℝ) :=
  (4 / 3) * (1 / 2 * density a.P a.Q r + balance a.P a.Q r) - W r * density a.P a.Q r

theorem Fits.count_integral (f : Fits m z V a) (hB : B ≠ 0) (h : MagneticWeight m M W) :
    IntegrableOn (countResidual a W) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), countResidual a W r) =
        (readout m B V a.P a.Q - weightedCount W (radialLaw a.P a.Q)) * weight a.P a.Q := by
  have i := f.localized.norm.integrable.const_mul (1 / 2)
  have j := f.radial.balance_int f.localized
  have k := h.int f.localized.norm
  have t := (i.add j).const_mul (4 / 3)
  simp only [Pi.add_apply] at t
  have p := f.radial.weight_pos f.regular f.localized
  refine ⟨t.sub k, ?_⟩
  rw [f.radial.readout_eq f.regular f.localized f.mass hB,
    f.radial.magnetic_identity f.regular f.localized, count_law, betaMean, sub_mul,
    div_mul_cancel₀ _ p.ne']
  unfold countResidual
  rw [integral_sub t k, integral_const_mul, integral_add i j, integral_const_mul, ← weight]
  field_simp
  ring

theorem Fits.count_limit (f : Fits m z V a) (p : ∀ r, 0 < r → A r ∈ Icc 0 (r / 2)) :
    Tendsto (countFlux a A) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (countFlux a A) atTop (𝓝 0) := by
  have v (l : Filter ℝ) (i : ∀ᶠ r in l, 0 < r)
      (e : Tendsto (fun r => r * density a.P a.Q r) l (𝓝 0)) :
      Tendsto (countFlux a A) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e ?_ ?_
    · filter_upwards [i] with r hr
      unfold countFlux density
      have := (p _ hr).1
      positivity
    filter_upwards [i] with r hr
    unfold countFlux
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(p _ hr).2]) (density_positive (f.pos _ hr) _).le
  exact ⟨v _ self_mem_nhdsWithin (by
    simpa only [id_eq, zero_mul] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul
        f.regular.density_limits.1), v _ (eventually_gt_atTop 0) f.localized.tail⟩

theorem Fits.count_upper (f : Fits m z V a) (hB : B ≠ 0) (h : MagneticWeight m M W) :
    readout m B V a.P a.Q ≤ weightedCount W (radialLaw a.P a.Q) := by
  obtain ⟨A, e⟩ := h.2.2
  have l := f.count_limit (A := A) (fun r hr => (e r hr).1)
  have t := f.count_integral hB h
  have u := ray_below l.1 l.2 t.1 (by
    intro r hr
    obtain ⟨c, d, hd, hc, v, w⟩ := (e r hr).2
    refine ⟨_, ((hd.mul (f.radial.density_deriv hr)).const_mul _), ?_⟩
    have g := local_count a.P a.Q r hc v
    rw [countResidual, w]
    simp only [div_eq_mul_inv] at g ⊢
    linarith only [g])
  rw [t.2] at u
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left u (f.radial.weight_pos f.regular f.localized))

end Zitter.BoundElectron
