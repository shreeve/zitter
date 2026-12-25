/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTemplate

/-!
# A convex feasibility test for recovering g from position data
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- The cone is a relaxation of the pointwise identity for a pure 1s
Dirac state. There is no trial Hamiltonian, eigenvalue or charge profile.
All conditions except for the pointwise second-order cone are linear. -/
structure ConeDensity (m : ℝ) (n l j : ℝ → ℝ) : Prop where
  prob : IntegrableOn n (Ioi 0)
  unit : (∫ r in Ioi (0 : ℝ), n r) = 1
  scalar : IntegrableOn l (Ioi 0)
  nonneg : ∀ r, 0 < r → 0 ≤ n r
  cone : ∀ r, 0 < r → l r ^ 2 + j r ^ 2 ≤ n r ^ 2
  slope : ∀ r, 0 < r → HasDerivAt n (2 * l r / r - 2 * m * j r) r
  left : Tendsto (fun r => r * n r) (𝓝[>] 0) (𝓝 0)
  right : Tendsto (fun r => r * n r) atTop (𝓝 0)

/-- Linear objective on normalized densities. -/
def coneG (l : ℝ → ℝ) := 4 / 3 * (1 / 2 + ∫ r in Ioi (0 : ℝ), l r)

variable {m z B : ℝ} {V n l j : ℝ → ℝ} {a : Orbital}

theorem cone_zero (m : ℝ) (l j : ℝ → ℝ) : ¬ConeDensity m (fun _ => 0) l j := by
  intro h
  simpa using h.unit

theorem cone_excess (h : ConeDensity m n l j) :
    ¬ConeDensity m n (fun r => n r + 1) j := by
  intro k
  nlinarith only [h.nonneg _ one_pos, k.cone _ one_pos, sq_nonneg (j 1)]

theorem Fits.cone_state (f : Fits m z V a) (hB : B ≠ 0) :
    ∃ l j, ConeDensity m (radialLaw a.P a.Q) l j ∧ coneG l = readout m B V a.P a.Q := by
  let w := weight a.P a.Q
  have p : 0 < w := f.radial.weight_pos f.regular f.localized
  refine ⟨fun r => balance a.P a.Q r / w, fun r => flow a.P a.Q r / w, ?_, ?_⟩
  · refine ⟨f.law.1, f.law.2.1, (f.radial.balance_int f.localized).integrable.div_const _,
      fun r hr => (f.law.2.2 r hr).le, ?_, ?_, ?_, ?_⟩
    · intro r _
      rw [radialLaw, div_pow, div_pow, div_pow, ← add_div, add_comm, flow_square]
    · intro r hr
      exact ((f.radial.density_deriv hr).div_const w).congr_deriv (by ring)
    · have e := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul
        f.regular.density_limits.1
      simpa only [radialLaw, w, id_eq, ← mul_div_assoc, zero_mul, zero_div] using e.div_const w
    · simpa only [radialLaw, w, ← mul_div_assoc, zero_div] using f.localized.tail.div_const w
  rw [f.radial.readout_eq f.regular f.localized f.mass hB,
    f.radial.magnetic_identity f.regular f.localized, coneG, integral_div, betaMean]
  unfold w
  ring

theorem cone_plane {c x y u v a : ℝ} (h : 0 ≤ c) (e : c ^ 2 = x ^ 2 + y ^ 2)
    (p : 0 ≤ a) (q : u ^ 2 + v ^ 2 ≤ a ^ 2) : x * u + y * v ≤ c * a := by
  have b : (x * u + y * v) ^ 2 + (x * v - y * u) ^ 2 ≤ (c * a) ^ 2 := by
    rw [mul_pow, e]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left q
      (show 0 ≤ x ^ 2 + y ^ 2 by positivity))
  nlinarith only [mul_nonneg h p, b, sq_nonneg (x * v - y * u)]

end Zitter.BoundElectron
