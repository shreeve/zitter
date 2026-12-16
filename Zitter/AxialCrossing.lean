/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AxialSheetODE

/-!
# Forced crossing of the two amplitudes

The signed electric potential is strictly convex on a charged
nonzero sheet. Far enough in at least one direction, a ratio of
strictly ordered amplitudes would fall too fast to stay bounded.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 4 → ℝ
variable {m q : ℝ} {u : ℝ → State}

private theorem high_interval {h p : ℝ → ℝ}
    (d : ∀ x, HasDerivAt h (p x) x) (hp : StrictMono p) (R : ℝ) :
    ∃ a : ℝ, ∀ x ∈ Icc a (a + 3), R ≤ h x := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have tangent (a b : ℝ) : h a + p a * (b - a) ≤ h b := by
    rcases lt_trichotomy a b with l | e | l
    · obtain ⟨z, hz, f⟩ := exists_hasDerivAt_eq_slope h p l hc.continuousOn (fun y _ => d y)
      have w := (le_div_iff₀ (sub_pos.mpr l)).mp ((hp hz.1).le.trans_eq f)
      linarith only [w]
    · simp [e]
    obtain ⟨z, hz, f⟩ := exists_hasDerivAt_eq_slope h p l hc.continuousOn (fun y _ => d y)
    have w := (div_le_iff₀ (sub_pos.mpr l)).mp (f.symm.trans_le (hp hz.2).le)
    linarith only [w]
  rcases lt_or_ge (p 0) 0 with l | l
  · refine ⟨(R - h 0) / p 0 - 3, fun x hx => ?_⟩
    have e : x ≤ (R - h 0) / p 0 := by linarith only [hx.2]
    linarith only [(le_div_iff_of_neg l).mp e, tangent 0 x]
  have t := l.trans_lt (hp zero_lt_one)
  refine ⟨(R - h 1) / p 1 + 1, fun x hx => ?_⟩
  have e : (R - h 1) / p 1 ≤ x - 1 := by linarith only [hx.1]
  linarith only [(div_le_iff₀ t).mp e, tangent 1 x]

private theorem ratio_fall {f g df dg : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (lt : ∀ x, f x ^ 2 < g x ^ 2)
    (dec : ∀ x ∈ Icc a (a + 3), df x * g x - f x * dg x ≤ -(g x ^ 2)) : False := by
  have nz (x) : 0 < g x ^ 2 := (sq_nonneg _).trans_lt (lt x)
  have d (x) := (hf x).fun_div (hg x) (pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (nz x).ne')
  have b (x) : (f x / g x) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (nz x)]
    exact lt x
  have c : Continuous (fun x => f x / g x) :=
    continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope _ _ (show a < a + 3 by linarith)
    c.continuousOn (fun x _ => d x)
  have t := dec z (Ioo_subset_Icc_self hz)
  have l : (df z * g z - f z * dg z) / g z ^ 2 ≤ -1 := by
    rw [div_le_iff₀ (nz z)]
    simpa only [neg_one_mul] using t
  rw [e, div_le_iff₀ (by linarith : 0 < a + 3 - a)] at l
  nlinarith only [l, b a, b (a + 3), sq_nonneg (f a / g a - 1),
    sq_nonneg (f (a + 3) / g (a + 3) + 1)]

/-- In every nonzero charged global sheet the two amplitudes have
equal magnitude somewhere. The sign of the initial slope of the
electric potential is unrestricted. -/
theorem axial_sheet_crossing (hm : 0 ≤ m) (hq : q ≠ 0) (h : 0 < u 0 0 ^ 2 + u 0 1 ^ 2)
    (d : ∀ y, HasDerivAt u (axialSheetFlow m q (u y)) y) :
    ∃ y, u y 0 ^ 2 = u y 1 ^ 2 := by
  have dp (y) := (axial_flow_parts (d y)).2.2.2
  have hp : StrictMono (fun y => u y 3) := by
    apply strictMono_of_deriv_pos
    intro y
    rw [(dp y).deriv]
    exact mul_pos (sq_pos_of_ne_zero hq) (axial_density_pos hm h d y)
  obtain ⟨a, ha⟩ := high_interval (fun y => (axial_flow_parts (d y)).2.2.1) hp (m + 1)
  have df (y) := (axial_flow_parts (d y)).1
  have dg (y) := (axial_flow_parts (d y)).2.1
  have dec (x) (hx : x ∈ Icc a (a + 3)) :
      (m - u x 2) * (u x 0) ^ 2 - (m + u x 2) * (u x 1) ^ 2 ≤ -(u x 0 ^ 2 + u x 1 ^ 2) := by
    have w : m + 1 ≤ u x 2 := ha x hx
    have r : 1 ≤ m + u x 2 := by linarith only [hm, w]
    linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg (u x 0)),
      mul_le_mul_of_nonneg_right r (sq_nonneg (u x 1))]
  by_cases b : ∀ y, u y 0 ^ 2 < u y 1 ^ 2
  · exfalso
    refine ratio_fall (f := fun y => -u y 0) (a := a) (fun y => (df y).neg) dg ?_ ?_
    · simpa only [neg_sq] using b
    intro x hx
    linarith only [dec x hx, sq_nonneg (u x 0)]
  push Not at b
  obtain ⟨w, hw⟩ := b
  by_cases b : ∀ y, u y 1 ^ 2 < u y 0 ^ 2
  · exfalso
    refine ratio_fall (a := a) dg df b ?_
    intro x hx
    linarith only [dec x hx, sq_nonneg (u x 1)]
  push Not at b
  obtain ⟨v, hv⟩ := b
  have cf : Continuous (fun y => u y 0) :=
    continuous_iff_continuousAt.mpr fun y => (df y).continuousAt
  have cg : Continuous (fun y => u y 1) :=
    continuous_iff_continuousAt.mpr fun y => (dg y).continuousAt
  obtain ⟨y, _, e⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ v) (mem_univ w)
    (cf.pow 2).continuousOn (cg.pow 2).continuousOn hv hw
  exact ⟨y, e⟩

end Zitter.SelfField
