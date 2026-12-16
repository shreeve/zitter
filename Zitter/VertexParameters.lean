/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VertexLoop

/-!
# Three propagators with the Feynman prescription

For a common positive imaginary part the parameter formula is an equality of complex
integrals, including when the real parts have different signs or vanish. The momentum
shift is a separate identity. The energy contour is treated in WickContour and WickEnergy.
-/

noncomputable section
namespace Zitter.Vertex

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}

open MeasureTheory Set

private def blend (a b : ℂ) (x : ℝ) : ℂ :=
  b + (x : ℂ) * (a - b)

private lemma blend_im {a b : ℂ} (h : a.im = b.im) (x : ℝ) :
    (blend a b x).im = b.im := by
  simp [blend, h]

private lemma blend_nz {a b : ℂ} (h : a.im = b.im) (hb : 0 < b.im) (x : ℝ) :
    blend a b x ≠ 0 := by
  intro e
  have u := blend_im h x
  rw [e, Complex.zero_im] at u
  exact hb.ne u

private lemma blend_deriv (a b : ℂ) (x : ℝ) :
    HasDerivAt (blend a b) (a - b) x := by
  have d : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  simpa only [one_mul] using! (d.mul_const (a-b)).const_add b

private lemma ratio_deriv {a b : ℂ} (h : a.im = b.im) (hb : 0 < b.im) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) / blend a b t) (b / (blend a b x)^2) x := by
  have dx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have d := dx.div (blend_deriv a b x) (blend_nz h hb x)
  rw [one_mul, show blend a b x - (x : ℂ) * (a-b) = b by unfold blend; ring] at d
  exact d

private lemma blend_cont {a b : ℂ} (h : a.im = b.im) (hb : 0 < b.im) :
    Continuous (fun x : ℝ => b / (blend a b x)^2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have dx := blend_deriv a b x
  exact (hasDerivAt_const x b).continuousAt.div (dx.continuousAt.pow 2)
    (pow_ne_zero 2 (blend_nz h hb x))

private lemma end_value (a b : ℂ) :
    ((1 : ℝ) : ℂ) / blend a b 1 - ((0 : ℝ) : ℂ) / blend a b 0 = 1 / a := by
  simp [blend]

private lemma combine_raw {a b : ℂ} (h : a.im = b.im) (hb : 0 < b.im) :
    (∫ x : ℝ in 0..1, b / (blend a b x)^2) = 1 / a := by
  have d (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) := ratio_deriv h hb x
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (t : ℂ) / blend a b t) (f' := fun t => b / blend a b t ^ 2)
    d ((blend_cont h hb).intervalIntegrable 0 1)).trans (end_value a b)

private lemma combine_two {a b : ℂ} (h : a.im = b.im) (hb : 0 < b.im) :
    (∫ x : ℝ in 0..1, 1 / (blend a b x)^2) = 1 / (a * b) := by
  have nz : b ≠ 0 := by intro e; simp [e] at hb
  have aux (z : ℂ) : 1 / z = b / z / b := by rw [div_right_comm b, div_self nz]
  calc
    _ = ∫ x : ℝ in 0..1, b / (blend a b x)^2 / b :=
      intervalIntegral.integral_congr fun x _ => aux _
    _ = _ := by rw [intervalIntegral.integral_div, combine_raw h hb, div_div]

private lemma combine_square {a b : ℂ} (h : a.im = b.im) (hb : 0 < b.im) :
    (∫ x : ℝ in 0..1, 2 * (x : ℂ) / (blend a b x)^3) = 1 / a^2 / b := by
  have nz : b ≠ 0 := by intro e; simp [e] at hb
  have d (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => ((t : ℂ) / blend a b t)^2 / b)
        (2 * (x : ℂ) / blend a b x ^ 3) x := by
    have n := blend_nz h hb x
    convert ((ratio_deriv h hb x).pow 2).div_const b using 1
    norm_num
    field_simp
  have c : Continuous (fun x : ℝ => 2 * (x : ℂ) / (blend a b x)^3) :=
    (continuous_const.mul Complex.continuous_ofReal).div ((continuous_iff_continuousAt.mpr
      fun x => (blend_deriv a b x).continuousAt).pow 3) fun x => pow_ne_zero _ (blend_nz h hb x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)]
  simp [blend]

/-- Feynman parametrization, proved for denominators with a common +iε.
Coordinates are x = r v, y = r (1-v), z = 1-r. The factor 2r includes
the simplex Jacobian and the factor of two for three propagators. -/
theorem three_propagators (a b c : ℂ) (ha : a.im = c.im) (hb : b.im = c.im)
    (hc : 0 < c.im) :
    (∫ v : ℝ in 0..1, ∫ r : ℝ in 0..1, 2 * (r : ℂ) /
      ((r : ℂ) * v * a + (r : ℂ) * (1 - v) * b + (1 - r : ℂ) * c)^3) =
      1 / (a * b * c) := by
  have ab := ha.trans hb.symm
  have eq (v r : ℝ) :
      (r : ℂ) * v * a + (r : ℂ) * (1 - v) * b + (1 - r : ℂ) * c =
      blend (blend a b v) c r := by unfold blend; ring
  have e (v : ℝ) := combine_square ((blend_im ab v).trans hb) hc
  simp only [eq, e]
  rw [intervalIntegral.integral_div, combine_two ab (hb.symm ▸ hc), div_div]

/-- Euclidean denominator offset at photon mass squared w. -/
def offset (m t w x y : ℝ) : ℝ := (x+y)^2 * m^2 - x*y*t + (1-x-y)*w

/-- Completing the square in the Minkowski denominators with the on-shell
hypotheses as the only kinematic inputs. The photon may be massive. -/
theorem vertex_shift (hp : Q p = m ^ 2) (hk : Q k = m ^ 2) (l : Spacetime) (w x y : ℝ) :
    x * (Q (p-l) - m^2) + y * (Q (k-l) - m^2) + (1-x-y) * (Q l - w) =
      Q (l - center p k x y) - offset m (Q (k-p)) w x y := by
  simp only [center, offset, Q_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hp hk ⊢
  linear_combination (x-x^2-x*y) * hp + (y-y^2-x*y) * hk

end Zitter.Vertex
