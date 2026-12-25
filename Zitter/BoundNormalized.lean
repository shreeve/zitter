/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundResponse

/-!
# Normalizability and a mass-independent electron prediction
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m a r c : ℝ} {P Q : ℝ → ℝ}

/-- Up to normalization, the projected density is a gamma density. -/
theorem ground_density (m a : ℝ) (hr : 0 < r) :
    density (ground m a) (small m a) r =
      (1 + ratio a ^ 2) * (r ^ (2 * root a) * exp (-(2 * (m * a)) * r)) := by
  rw [density, small, ground, two_mul (root a), Real.rpow_add hr]
  rw [show -(2 * (m * a)) * r = -(m * a) * r + -(m * a) * r by ring, Real.exp_add]
  ring

theorem density_of_floor (hm : 0 < m) (ha : 0 < a) (hu : a < 1)
    (h : Radial m (m * root a) (point a) P Q) (b : Regular P Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, 0 < r → density P Q r =
      C * (r ^ (2 * root a) * exp (-(2 * (m * a)) * r)) := by
  obtain ⟨c, nc, hc⟩ := h.unique_floor b hm ha hu (point_bounds ha)
  refine ⟨c ^ 2 * (1 + ratio a ^ 2), by positivity, fun r hr => ?_⟩
  rw [mul_assoc, ← ground_density m a hr, density, (hc r hr).1, (hc r hr).2.1,
    density]
  ring

theorem power_int {s t : ℝ} (hs : -1 < s) (ht : 0 < t) :
    IntegrableOn (fun r : ℝ => r ^ s * exp (-t * r)) (Ioi 0) := by
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos ht

theorem Radial.floor_localized (h : Radial m (m * root a) (point a) P Q)
    (b : Regular P Q) (hm : 0 < m) (ha : 0 < a) (hu : a < 1) : Localized P Q := by
  obtain ⟨C, _, hc⟩ := density_of_floor hm ha hu h b
  have t := root_pos ha hu
  have ht : 0 < 2 * (m * a) := by positivity
  have h1 (r : ℝ) (hr : 0 < r) :
      C * (r ^ (2 * root a + 1) * exp (-(2 * (m * a)) * r)) = r * density P Q r := by
    rw [hc r hr, Real.rpow_add hr, Real.rpow_one]
    ring
  constructor
  · exact IntegrableOn.congr_fun
      ((power_int (s := 2 * root a) (by linarith) ht).integrable.const_mul C)
      (fun r hr => (hc r hr).symm) measurableSet_Ioi
  · exact IntegrableOn.congr_fun
      ((power_int (s := 2 * root a + 1) (by linarith) ht).integrable.const_mul C)
      (fun r hr => h1 r hr) measurableSet_Ioi
  · have tp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (2 * root a + 1) _ ht).const_mul C
    rw [mul_zero] at tp
    exact tp.congr' (eventually_atTop.2 ⟨1, fun r hr => h1 r (by linarith)⟩)

/-- The magnetic prediction is forced for every regular lowest state. No prescribed
relative amplitude, square integrability, normalization or small-coupling expansion. -/
theorem Radial.ground_g (h : Radial m (m * root a) (point a) P Q)
    (b : Regular P Q) (hm : 0 < m) (ha : 0 < a) (hu : a < 1) :
    response m P Q = diracG a :=
  h.floor_g b (h.floor_localized b hm ha hu) hm ha hu

theorem response_ground (hm : 0 < m) (ha : 0 < a) (hu : a < 1) :
    response m (ground m a) (small m a) = diracG a :=
  (ground_radial m ha hu).ground_g (ground_regular hm ha hu) hm ha hu

end Zitter.BoundElectron
