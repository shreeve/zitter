/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DressedEnergy

/-!
# An absolute energy bound uniform in the spectral mass

The two moving photon poles approach large real energies with the
spectral mass. We dominate by three translated integrable functions,
so the integrated cost is bounded by a constant divided by mass squared.
-/

noncomputable section
namespace Zitter.Dressed
open Complex Causal Vertex MeasureTheory

variable {n : ℕ} {ε m w : ℝ} {p k : Spacetime}

private def bump (x : ℝ) := (1+x^2)⁻¹

private theorem near (x r : ℝ) (hε : 0 < ε)
    (h : (x - r) ^ 2 ≤ |x ^ 2 - r ^ 2|) :
    1/‖pole ε (x ^ 2 - r ^ 2)‖ ≤ (1+1/ε) * bump (x - r) := by
  let Z := pole ε (x ^ 2 - r ^ 2)
  have a : ε ≤ ‖Z‖ := by simpa [Z,pole,sq] using im_le_norm Z
  have b : |x ^ 2 - r ^ 2| ≤ ‖Z‖ := by simpa [Z,pole,sq] using abs_re_le_norm Z
  have c := hε.trans_le a
  unfold bump
  rw [← div_eq_mul_inv, div_le_div_iff₀ c (by positivity)]
  have d := one_le_div hε |>.mpr a
  rw [add_mul, one_mul, one_mul, div_mul_eq_mul_div, one_mul]
  linarith

private theorem photon_norm (q : Space) (hw : 0 < w) (hε : 0 < ε) (x : ℝ) :
    let r := Real.sqrt (magnitude q + w)
    1/‖invariant ε q x - w‖ ≤ (1+1/ε) * (bump (x - r) + bump (x + r)) := by
  let r := Real.sqrt (magnitude q + w)
  have rr := Real.sq_sqrt (add_nonneg (magnitude_nonneg q) hw.le)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have e : invariant ε q x - w = pole ε (x ^ 2 - r ^ 2) := by
    simp only [invariant, pole, minkowski, r, rr]
    push_cast
    ring
  change 1/‖invariant ε q x - w‖ ≤ (1+1/ε) * (bump (x - r) + bump (x + r))
  rw [e]
  have aux (y : ℝ) (hy : 0 ≤ y) : (y-r)^2 ≤ |y^2-r^2| := by
    rcases le_total y r with h|h
    · exact le_trans (by nlinarith : (y-r)^2 ≤ -(y^2-r^2)) (neg_le_abs _)
    exact le_trans (by nlinarith : (y-r)^2 ≤ y^2-r^2) (le_abs_self _)
  have b (y : ℝ) : 0 ≤ bump y := by unfold bump; positivity
  rcases le_total 0 x with hx|hx
  · exact (near x r hε (aux x hx)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (b _)) (by positivity))
  have t := near (-x) r hε (aux _ (neg_nonneg.mpr hx))
  rw [neg_sq, ← neg_add', show bump (-(x + r)) = bump (x + r) by simp only [bump, neg_sq]] at t
  exact t.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (b _)) (by positivity))

private def three (ε r x : ℝ) := bump x + (1+1/ε)*(bump (x - r) + bump (x + r))

private theorem bump_int : Integrable bump := integrable_inv_one_add_sq

private theorem three_int (ε r : ℝ) : Integrable (three ε r) :=
  bump_int.add (((bump_int.comp_sub_right r).add (bump_int.comp_add_right r)).const_mul _)

private theorem three_area (ε r : ℝ) :
    (∫ x, three ε r x) = ∫ x, three ε 0 x := by
  have e (s : ℝ) : (∫ x, three ε s x) =
      (∫ x, bump x) + (1+1/ε) * ((∫ x, bump x) + ∫ x, bump x) := by
    unfold three
    have j : Integrable (fun x => bump (x - s) + bump (x + s)) :=
      (bump_int.comp_sub_right s).add (bump_int.comp_add_right s)
    rw [integral_add bump_int (j.const_mul _), integral_const_mul,
      integral_add (bump_int.comp_sub_right s) (bump_int.comp_add_right s),
      integral_sub_right_eq_self, integral_add_right_eq_self]
  exact (e r).trans (e 0).symm

private theorem energy_bound (q : Space) (hw : 0 < w) (hε : 0 < ε) (x : ℝ) :
    w/(1+x^2) / ‖invariant ε q x - w‖ ≤ three ε (Real.sqrt (magnitude q+w)) x := by
  let A := ‖invariant ε q x - w‖
  have ha : ε ≤ A := by simpa [invariant,pole,A] using im_le_norm (invariant ε q x - w)
  have t : |x^2 - magnitude q - w| ≤ A := by
    simpa [invariant,pole,A,minkowski,sq] using abs_re_le_norm (invariant ε q x - w)
  have l : w ≤ A + (1+x^2) := by
    linarith [neg_le_abs (x^2 - magnitude q - w), magnitude_nonneg q]
  refine le_trans ?_ (add_le_add_right (photon_norm q hw hε x) (bump x))
  unfold bump
  change w/(1+x^2) / A ≤ (1+x^2)⁻¹ + 1/A
  have hA := hε.trans_le ha
  have b : 0 < 1+x^2 := by positivity
  field_simp
  linarith


/-- The energy integral of the absolute value has the same heavy-mass
decay as the static magnetic term. This precedes the contour rotation. -/
theorem energy_decay (G : Fin 4 → SpinMatrix n) (hm : Q p = m ^ 2) (hk : Q k = m ^ 2)
    (hε : 0 < ε) (q : Space) :
    ∃ B ≥ (0 : ℝ), ∀ w : ℝ, 0 < w → (∫ x, ‖line G m w ε p k q x‖) ≤ B / w := by
  obtain ⟨C,hC,c⟩ := fermions_bound G m hε p k q
  let L := ∫ x, three ε 0 x
  have hL : 0 ≤ L := by
    exact integral_nonneg fun x => by unfold three bump; positivity
  refine ⟨C*L, by positivity, ?_⟩
  intro w hw
  let r := Real.sqrt (magnitude q+w)
  rw [le_div_iff₀' hw, ← integral_const_mul, show L = _ from (three_area ε r).symm,
    ← integral_const_mul]
  apply integral_mono (((line_formula G hm hk hε w q).1.norm.const_mul w))
    ((three_int ε r).const_mul C)
  intro x
  change w * ‖line G m w ε p k q x‖ ≤ C * three ε r x
  rw [line_eq, norm_div]
  calc
    _ ≤ w * (C / (1 + x^2) / ‖invariant ε q x - w‖) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (c x) (norm_nonneg _)) hw.le
    _ = C * (w / (1 + x^2) / ‖invariant ε q x - w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (energy_bound q hw hε x) hC

end Zitter.Dressed
