/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SymmetricFlat

/-!
# Flat directions and ordered spectra

A permutation-invariant polynomial of total degree five or less cannot
have a strict local minimum at any ordered positive triple. This holds
even with the sum and pair sum fixed. An ordered triple is determined
by its sum, pair sum and product.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

open Filter Topology MvPolynomial
private abbrev Potential := MvPolynomial (Fin 3) ℝ
variable {x y z u v w : ℝ} {V : Potential}

/-- Every neighborhood contains a different ordered positive triple
with the same sum and pair sum and no higher value. -/
theorem symmetric_competitor (hs : V.IsSymmetric) (hd : V.totalDegree ≤ 5)
    (hx : 0 < x) (hy : x < y) (hz : y < z)
    {P : (Fin 3 → ℝ) → Prop} (hp : ∀ᶠ v in 𝓝 ![x, y, z], P v) :
    ∃ u v w : ℝ, 0 < u ∧ u < v ∧ v < w ∧ P ![u, v, w] ∧ u ≠ x ∧
      u + v + w = x + y + z ∧ u * v + v * w + w * u = x * y + y * z + z * x ∧
      eval ![u, v, w] V ≤ eval ![x, y, z] V := by
  by_contra h
  have ht := triple_variation hy hz hp
  have hm : ∀ᶠ t in 𝓝 ![x, y, z], t 0 + t 1 + t 2 = x + y + z →
      t 0 * t 1 + t 1 * t 2 + t 2 * t 0 = x * y + y * z + z * x → eval ![x, y, z] V ≤ eval t V := by
    have he : ∀ᶠ t in 𝓝 ![x, y, z], 0 < t 0 ∧ t 0 < t 1 ∧ t 1 < t 2 := by
      have c (i : Fin 3) := (continuous_apply i (A := fun _ : Fin 3 => ℝ)).continuousAt
        (x := ![x, y, z])
      exact (continuousAt_const.eventually_lt (c 0) hx).and
        (((c 0).eventually_lt (c 1) hy).and ((c 1).eventually_lt (c 2) hz))
    filter_upwards [hp, he] with t p e
    intro l r
    have te : ![t 0, t 1, t 2] = t := by funext i; fin_cases i <;> rfl
    by_cases h₀ : t 0 = x
    · have h₁ : t 1 = y := by
        have hp' : (t 1 - y) * (t 1 - z) = 0 := by
          rw [h₀] at l r
          linear_combination (x + t 1) * l - r
        rcases mul_eq_zero.mp hp' with eq | eq
        · exact sub_eq_zero.mp eq
        linarith [e.2.2]
      have h₂ : t 2 = z := by linarith
      rw [← te, h₀, h₁, h₂]
    exact le_of_not_gt fun gt => h ⟨t 0, t 1, t 2, e.1, e.2.1, e.2.2, te.symm ▸ p, h₀, l, r,
      by rw [te]; exact gt.le⟩
  have l := symmetric_flat hs hd hy hz hm
  have e : ∀ᶠ t in 𝓝[>] x, x < t ∧ ∃ u v : ℝ, t < u ∧ u < v ∧ P ![t, u, v] ∧
      t + u + v = x + y + z ∧ t * u + u * v + v * t = x * y + y * z + z * x ∧
      t * u * v = x * y * z + (t - x) * (t - y) * (t - z) :=
    eventually_mem_nhdsWithin.and (ht.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, hx', u, v, hu, hv, p, s, r, _⟩ := e.exists
  exact h ⟨t, u, v, hx.trans hx', hu, hv, p, hx'.ne', s, r,(l _ _ _ s r).le⟩

/-- The three elementary symmetric functions determine a sorted triple.
The conclusion does not depend on any mass relation. -/
theorem ordered_triple (hy : x < y) (hz : y < z) (hv : u < v) (hw : v < w)
    (hs : u + v + w = x + y + z) (hp : u * v + v * w + w * u = x * y + y * z + z * x)
    (hr : u * v * w = x * y * z) : u = x ∧ v = y ∧ w = z := by
  have e (t : ℝ) : (t - u) * (t - v) * (t - w) = (t - x) * (t - y) * (t - z) := by
    linear_combination -t ^ 2 * hs + t * hp - hr
  have hu : u = x := by
    rcases lt_trichotomy u x with h | h | h
    · have a := e u
      rw [sub_self, zero_mul, zero_mul] at a
      exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.ne)
        (sub_ne_zero.mpr (h.trans hy).ne))
        (sub_ne_zero.mpr ((h.trans hy).trans hz).ne) a.symm).elim
    · exact h
    have a := e x
    rw [sub_self, zero_mul, zero_mul] at a
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.ne)
      (sub_ne_zero.mpr (h.trans hv).ne))
      (sub_ne_zero.mpr ((h.trans hv).trans hw).ne) a).elim
  have r : (v - y) * (v - z) = 0 := by
    rw [hu] at hs hp
    linear_combination (x + v) * hs - hp
  rcases mul_eq_zero.mp r with h | h
  · exact ⟨hu, sub_eq_zero.mp h, by linarith⟩
  linarith

end Zitter.Spectroscopy
