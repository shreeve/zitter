/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundNormalization

/-!
# A lower bound on central electron density from an energy cap
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z m E r R δ x : ℝ} {P Q V : ℝ → ℝ}

/-- In the inner region the radial shell density increases. -/
theorem Radial.inner_mass (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (hr : 0 < R) (hs : m * z * R ≤ root z) :
    (∫ s in Ioc (0 : ℝ) R, density P Q s) ≤ R * density P Q R := by
  have inc : MonotoneOn (density P Q) (Ioc 0 R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun _ r' => (h.density_cont r'.1).continuousWithinAt)
      (fun _ r' => (h.density_deriv (interior_subset r').1).hasDerivWithinAt) ?_
    intro r r'
    obtain ⟨r₀, r₁⟩ := mem_Ioc.mp (interior_subset r')
    obtain ⟨q, b⟩ := h.compare_ratio d v p hm hz hu he hE r₀
    have k := component_bounds hz hu (p r r₀) q b
    have n := (density_positive (p r r₀) Q).le
    have a := (mul_le_mul_of_nonneg_left r₁ (mul_pos hm hz).le).trans hs
    rw [sub_nonneg, le_div_iff₀ r₀]
    unfold flow
    linarith only [k.2.2.1, mul_le_mul_of_nonneg_right a n,
      mul_le_mul_of_nonneg_left k.2.1 (mul_pos hm r₀).le]
  have i : IntegrableOn (fun _ => density P Q R) (Ioc (0 : ℝ) R) :=
    integrableOn_const (by simp)
  have t := setIntegral_mono_on (l.norm.mono_set Ioc_subset_Ioi_self) i measurableSet_Ioc
    (fun _ h' => inc h' ⟨hr, le_rfl⟩ h'.2)
  simpa only [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hr.le,
    smul_eq_mul] using t

/-- The factor multiplying m^3 in the central density estimate.
x is the dimensionless comparison radius m z R. -/
def centralBound (z δ x : ℝ) :=
  4 * z ^ 3 * (1 - 110 * δ) / (1 + 2 * x + 2 * x ^ 2 + 4 * x ^ 3 + 16 * δ / x)

theorem Radial.density_floor (h : Radial m E V P Q)
    (d : Regular P Q) (l : Localized P Q) (v : Source V) (p : ∀ r, 0 < r → 0 < P r)
    (hm : 0 < m) (hz : 0 < z) (hu : z < 1) (he : m * root z ≤ E) (hE : E < m)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0)
    (nd : 0 ≤ δ) (ed : 110 * δ < 1) (bd : E / m - root z ≤ z ^ 2 * δ)
    (hr : 0 < R) (hs : m * z * R ≤ root z) :
    m ^ 3 * centralBound z δ (m * z * R) * weight P Q ≤ density P Q R / R ^ 2 := by
  let t := m * z
  have a := h.inner_mass d l v p hm hz hu he hE hr hs
  have k := mul_pos hm hz
  have b := exterior_integral (K := 2 * t * (1 - 110 * δ))
    (H := fun r => exteriorTest t δ r * density P Q r) hr l.norm
    (fun r r' => mul_nonneg (by unfold exteriorTest majorant t; positivity)
      (density_positive (p r r') Q).le)
    (fun _ r' => h.exterior_step d v p hm hz hu he hE w nd bd r')
  have e : weight P Q = (∫ s in Ioc (0 : ℝ) R, density P Q s) +
      ∫ s in Ioi R, density P Q s := by
    rw [weight, ← Ioc_union_Ioi_eq_Ioi hr.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (l.norm.mono_set Ioc_subset_Ioi_self) (l.norm.mono_set (Ioi_subset_Ioi hr.le))]
  have c : 2 * t * (1 - 110 * δ) * weight P Q ≤
      (exteriorTest t δ R + 2 * t * R) * density P Q R := by
    have i : 0 < t := k
    have j : 0 < 1 - 110 * δ := by linarith
    rw [e, mul_add]
    linarith only [b, mul_le_mul_of_nonneg_left a
      (show 0 ≤ 2 * t * (1 - 110 * δ) by positivity),
      show 0 ≤ t * R * δ * density P Q R from mul_nonneg (by positivity)
        (density_positive (p R hr) Q).le]
  have j : 2 * (t * R) ^ 2 * (exteriorTest t δ R + 2 * t * R) =
      1 + 2 * (t * R) + 2 * (t * R) ^ 2 + 4 * (t * R) ^ 3 + 16 * δ / (t * R) := by
    have : 0 < t := k
    unfold exteriorTest majorant
    field_simp
    ring
  have o := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2 * (t * R) ^ 2)
  rw [← mul_assoc _ (exteriorTest _ _ _ + _), j] at o
  unfold t at o
  rw [centralBound, ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [o]

end Zitter.BoundElectron
