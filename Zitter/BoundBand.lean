/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagnitude

/-!
# A two-sided prediction for the ordinary and reduced magnetic shifts
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E b δ x r s A C t B M p G d q Q₀ : ℝ} {P Q : ℝ → ℝ}

/-- Convert charge and energy enclosures into lower bounds.
The charge moments are scaled by the supplied mass. -/
theorem lower_interval (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (reg : Regular P Q) (pos : ∀ r, 0 < r → 0 < P r)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (a : μ.real univ * (r / m) ^ 2 ≤ ∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ)
    (c : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (t / m) ^ 3)
    (ae : E / m - root (μ.real univ) ≤ B)
    (nr : 0 < r) (nc : 0 ≤ C) (na : 0 ≤ A)
    (nd : 0 ≤ δ) (ed : 110 * δ < 1) (bd : B ≤ (μ.real univ) ^ 2 * δ)
    (hx : 0 < x) (xs : x ≤ root (μ.real univ)) (hc : C ≤ centralBound (μ.real univ) δ x)
    (ac : μ.real univ * (2 + (2 - 2 * root (μ.real univ)) / x) ≤ A)
    (hp : 1 < p) (pl : p ≤ 2 * root (μ.real univ))
    (hd : 0 < d) (dh : d ≤ 1 - root (μ.real univ)) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    energyFloor z C A r t ≤ E / m - root z ∧
    residualFloor p d B (chargeFloor z C A r t) ≤ -reducedShift z g (E / m) := by
  have v := spherical_source μ
  have w := shells_above_point μ
  have hu := (subcritical hz hs).1
  have h' := h.radial
  have he := h'.lower_bound reg hz hu ha w
  have hE := (mul_pos hm (root_pos hz hu)).trans_le he
  have u := h'.below_mass reg v.1 pos hm
  have l := h'.localized reg v.1 v.2 pos hE u
  have sg := (reduced_g_sign μ hz hs hm ha hb h reg pos).1
  have y := h'.both_floors μ reg l hz hu hm hE nr nc na i j a c
    (fun _ hr => h'.density_line reg l v.1 pos hm hz hu he u w nd ed (ae.trans bd)
      hx xs nc hc na ac hr)
  have o := h'.average_opposite reg l v.1 pos hm hz hu he u w v.2
  have ne : 0 ≤ E / m - root (μ.real univ) := sub_nonneg.mpr
    ((le_div_iff₀ hm).mpr (by rwa [mul_comm]))
  refine ⟨y.1, residual_lower_arithmetic hz hu hp pl hd dh ne ae (h'.inferred_mean reg l hm hb)
    (h'.beta_lt_one reg l pos) sg ?_ y.2 o⟩
  linarith only [h'.charge_virial reg l hm w v.2]

theorem central_enclosure (n : 0 < q) (u : q ≤ s) (h : s ≤ Q₀)
    (hu : s < 1) (pl : p ≤ 2 * root s)
    (nd : 0 ≤ δ) (ed : 110 * δ < 1) (hx : 0 < x)
    (bd : B ≤ q ^ 2 * δ) (hc : C ≤ centralBound q δ x)
    (ac : Q₀ * (2 + (2 - p) / x) ≤ A) :
    B ≤ s ^ 2 * δ ∧ C ≤ centralBound s δ x ∧ s * (2 + (2 - 2 * root s) / x) ≤ A := by
  have hp := n.trans_le u
  have := hp.trans_le h
  have e : 0 ≤ 2 - 2 * root s := by linarith [root_lt_one hp hu]
  have f : 0 ≤ 1 - 110 * δ := by linarith
  refine ⟨bd.trans (by gcongr), hc.trans ?_, le_trans ?_ ac⟩
  · unfold centralBound
    gcongr
  · gcongr

theorem rounded_floors {g e y L U : ℝ}
    (n : 0 < q) (u : q ≤ s) (pl : p ≤ 2 * root s) (hp : 1 < p)
    (nc : 0 ≤ C) (ny : 0 ≤ y) (l : 0 ≤ r ^ 2 / 6 - A * t ^ 3 / 12)
    (j : 0 ≤ r ^ 3 - 9 / 10 * A * r * t ^ 3)
    (ef : energyFloor s C A r t ≤ e - root s)
    (rf : residualFloor p d B (chargeFloor s C A r t) ≤ -reducedShift s g e)
    (rg : -U < reducedShift s g e)
    (a : y ≤ energyFloor q C A r t)
    (b : G ≤ 4 / 3 * (1 + p) * y - U)
    (c : L ≤ residualFloor p d B (chargeFloor q C A r t)) :
    y ≤ e - root s ∧ G ≤ g - diracG s ∧ reducedShift s g e ≤ -L := by
  have v : y ≤ e - root s := a.trans (le_trans (by unfold energyFloor; gcongr) ef)
  have i : chargeFloor q C A r t ≤ chargeFloor s C A r t := by
    unfold chargeFloor
    gcongr
  have k : L ≤ -reducedShift s g e :=
    c.trans (le_trans (by unfold residualFloor; gcongr) rf)
  refine ⟨v, ?_, by linarith only [k]⟩
  unfold reducedShift at rg
  linarith only [b, rg, mul_le_mul (add_le_add_right pl 1) v ny (by linarith : 0 ≤ 1 + 2 * root s)]

end Zitter.BoundElectron
