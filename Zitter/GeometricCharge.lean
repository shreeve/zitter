/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib

/-!
# A dimensional ruler from charge and Newton's constant

Assume the unwarped Einstein kinetic normalization with one
canonically normalized Maxwell field, in ℏ = c = 1 units. The
internal momentum supplies both a charge and a nonnegative term
in the squared mass.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {G κ q α k m M : ℝ}

/-- The product-circle normalization and the horizontal coupling
determine a length scale. Equality in the lower mass bound requires
the bulk mass to vanish. -/
theorem circle_charge_scale (hg : 0 < G) (hn : κ ^ 2 = 16 * π * G)
    (hq : q = κ * k) (ha : q ^ 2 = 4 * π * α) (hm : m ^ 2 = M ^ 2 + k ^ 2) :
    α = 4 * G * k ^ 2 ∧ α ≤ 4 * G * m ^ 2 ∧ (α = 4 * G * m ^ 2 ↔ M = 0) := by
  have he : α = 4 * G * k ^ 2 := by
    rw [hq, mul_pow, hn] at ha
    apply mul_left_cancel₀ (by positivity : (4 : ℝ) * π ≠ 0)
    linarith
  refine ⟨he, by nlinarith [mul_nonneg hg.le (sq_nonneg M)], ?_⟩
  rw [he, mul_right_inj' (by positivity)]
  constructor
  · intro h
    nlinarith
  · rintro rfl
    linarith

/-- In a single circle sector of fixed bulk mass, equal charge fixes
the momentum, so it fixes the nonnegative mass as well. -/
theorem equal_charge_equal_mass {k' m' : ℝ} (hn : κ ≠ 0)
    (hq : κ * k = κ * k') (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (h : m ^ 2 = M ^ 2 + k ^ 2) (h' : m' ^ 2 = M ^ 2 + k' ^ 2) : m = m' := by
  rw [mul_left_cancel₀ hn hq] at h
  nlinarith

/-- Arbitrarily many flat directions with any positive metric
still give the charge bound. Neutral momenta and nonnegative
bulk mass can only raise the required rest energy. -/
theorem flat_charge_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K p : E) (hn : ‖K‖ ^ 2 = 16 * π * G)
    (hq : q = inner ℝ K p) (ha : q ^ 2 = 4 * π * α) (hm : ‖p‖ ^ 2 ≤ m ^ 2) :
    α ≤ 4 * G * m ^ 2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm K p) 2
  rw [sq_abs, ← hq, ha, mul_pow] at hh
  have hv := hh.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  rw [hn] at hv
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 4 * π)
  linarith

/-- Even partial geometrization is constrained. If the geometric
charge is a signed fraction f of the measured one, the same broad
electron interval used in the gap test forces f² below 10⁻⁴². -/
theorem geometric_fraction {f L : ℝ} (hg : G * L = 1) (hl : 0 < L)
    (ha : 1 / 138 ≤ α) (hs : 560 * 10 ^ 42 ≤ L / m ^ 2)
    (hb : f ^ 2 * α ≤ 4 * G * m ^ 2) : f ^ 2 < 1 / 10 ^ 42 := by
  have hm : m ≠ 0 := by rintro rfl; norm_num at hs
  have hp : 0 < G := pos_of_mul_pos_left (by linarith : 0 < G * L) hl.le
  rw [le_div_iff₀ (by positivity)] at hs
  have ht := mul_le_mul_of_nonneg_left hs hp.le
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg f)]

/-- The radius r = 1/(2m) obeys α r² ≤ G in the pure flat case.
The conclusion uses a nonzero mass and fixed gravitational units. -/
theorem circle_ruler {r : ℝ} (hr : 2 * m * r = 1) (hb : α ≤ 4 * G * m ^ 2) :
    α * r ^ 2 ≤ G := by
  have he := mul_le_mul_of_nonneg_right hb (sq_nonneg r)
  linarith only [he, congrArg (fun x => G * x ^ 2) hr]

end Zitter.MassScale
