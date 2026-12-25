/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundAverage

/-!
# A priori comparison with the known point wave
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z m E r : ℝ} {V P Q : ℝ → ℝ}

/-- A decreasing observable has its largest mean on the point wave. -/
theorem Radial.decreasing_reference {F : ℝ → ℝ} (h : Radial m E V P Q)
    (d : Regular P Q) (l : Localized P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (dec : AntitoneOn F (Ioi 0))
    (a : IntegrableOn (fun r => F r * density P Q r) (Ioi 0))
    (u : IntegrableOn (fun r => F r * density (ground m z) (small m z) r) (Ioi 0)) :
    (∫ r in Ioi (0 : ℝ), F r * density P Q r) / weight P Q ≤
      (∫ r in Ioi (0 : ℝ), F r * density (ground m z) (small m z) r) /
        weight (ground m z) (small m z) := by
  let U := density (ground m z) (small m z)
  let c := weight P Q / weight (ground m z) (small m z)
  let D := fun r => density P Q r - c * U r
  have g := ground_radial m hz hu
  have b := ground_regular hm hz hu
  have j := g.floor_localized b hm hz hu
  have n := g.weight_pos b j
  have k := h.weight_pos d l
  have i : IntegrableOn D (Ioi 0) := l.norm.integrable.sub (j.norm.integrable.const_mul c)
  have eq : (∫ r in Ioi (0 : ℝ), D r) = 0 := by
    unfold D U
    rw [integral_sub l.norm (j.norm.integrable.const_mul c), integral_const_mul,
      ← weight, ← weight, sub_eq_zero]
    exact (div_mul_cancel₀ _ n.ne').symm
  have cts (r : ℝ) (hr : 0 < r) : ContinuousAt D r :=
    (h.density_cont hr).sub (continuousAt_const.mul (g.density_cont hr))
  obtain ⟨R, hr, hR⟩ := zero_average_crossing i eq cts
  have mo : MonotoneOn (fun r => D r / U r) (Ioi 0) :=
    (h.law_bound d l v p hm hz hu he hE).1
  have e := u.integrable.const_mul c
  have f : IntegrableOn (fun r => F r * density P Q r -
      c * (F r * U r)) (Ioi 0) := a.integrable.sub e
  have t := setIntegral_mono_on f (i.integrable.const_mul (F R)) measurableSet_Ioi
    (fun r r' => by
      have hp : 0 < U r := density_positive (ground_pos m z r') _
      rw [mul_left_comm c, ← mul_sub]
      change F r * D r ≤ F R * D r
      rcases le_total r R with x|x
      · have s := mo r' hr x
        dsimp only at s
        rw [hR, zero_div] at s
        exact mul_le_mul_of_nonpos_right (dec r' hr x)
          (by simpa only [zero_mul] using (div_le_iff₀ hp).mp s)
      · have s := mo hr r' x
        dsimp only at s
        rw [hR, zero_div] at s
        exact mul_le_mul_of_nonneg_right (dec hr r' x)
          (by simpa only [zero_mul] using (le_div_iff₀ hp).mp s))
  unfold U at t
  rw [integral_sub a e, integral_const_mul, integral_const_mul, eq, mul_zero, sub_nonpos] at t
  rw [div_le_div_iff₀ k n]
  exact (mul_le_mul_of_nonneg_right t n.le).trans_eq (by unfold c; field_simp)

/-- Moving probability outward can only reduce the mean missing charge,
because that charge decreases outward. -/
theorem Radial.missed_reference (h : Radial m E V P Q)
    (d : Regular P Q) (l : Localized P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (u : ConcaveOn ℝ (Ioi 0) (effective V)) :
    missed z V P Q ≤ missed z V (ground m z) (small m z) := by
  have g := ground_radial m hz hu
  have j := g.floor_localized (ground_regular hm hz hu) hm hz hu
  exact h.decreasing_reference d l v p hm hz hu he hE
    (fun _ hx _ hy t => sub_le_sub_left (v.charge hx hy t) _)
    (h.missed_int l w u) (g.missed_int j w u)

/-- Completing the square for the angular error controls the energy shift
by first-order perturbation theory, used as a rigorous bound. -/
theorem Radial.riccati_comparison (h : Radial m E V P Q) (hz : 0 < z) (hu : z < 1)
    (hr : 0 < r) (f : 0 < parallelPart z P Q r) :
    HasDerivAt (fun s => ground m z s ^ 2 * (tilt z P Q s / parallelPart z P Q s))
      ((V r - point z r - (E - m * root z)) * ground m z r ^ 2 -
       mixing m E z V r * (ground m z r * (tilt z P Q r / parallelPart z P Q r)) ^ 2) r := by
  refine (((ground_deriv m z hr).pow 2).mul
    ((h.tilt_deriv hz hu hr).fun_div (h.parallel_deriv hz hu hr) f.ne')).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

end Zitter.BoundElectron
