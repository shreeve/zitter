/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapCrossing

/-!
# Two bounds on the flux after a mass crossing

With a = b(1-b), the derivative of x^(-b) (P + b x M) only sees
the nonlinear remainder a M³/(x + M²). Comparing with the crossing
mass cubed bounds the effect of the whole remaining interval.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {M P : ℝ → ℝ} {L B b u : ℝ}

private theorem weighted_flux {t : ℝ}
    (h : LadderGap (fun _ => b * (1 - b)) L B M P) (ht : t ∈ Ioo 0 L) (C : ℝ) :
    HasDerivAt (fun x => (P x + b * x * M x + C) / x ^ b)
      ((b * (1 - b) * M t ^ 3 / (t + M t ^ 2) - b * C / t) / t ^ b) t := by
  have ht' := ht.1
  have d : 0 < t + M t ^ 2 := by positivity
  have dr := (hasDerivAt_id' t).rpow_const (p := b) (Or.inl ht'.ne')
  have du := ((hasDerivAt_id' t).const_mul b).fun_mul (h.dm t ht)
  have dt := rpow_pos_of_pos ht' b
  refine ((((h.dp t ht).add du).add_const C).fun_div dr dt.ne').congr_deriv ?_
  dsimp
  rw [rpow_sub_one ht'.ne']
  field_simp
  ring

/-- Below the critical point, control the flux between a crossing u
and every larger squared momentum v, including the ultraviolet boundary.
The power loss is explicit and the denominator stays nonlinear. -/
theorem LadderGap.flux_window (h : LadderGap (fun _ => b * (1 - b)) L B M P)
    (hb : 0 < b) (hb' : b < 1) (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : u ∈ Ioc 0 L) (he : M u ^ 2 = u) :
    ∀ v ∈ Icc u L, (b / 2) * u * M u / u ^ b ≤ (P v + b * v * M v) / v ^ b ∧
      (P v + b * v * M v) / v ^ b ≤ u * M u / u ^ b := by
  have ha : 0 < b * (1 - b) := mul_pos hb (sub_pos.mpr hb')
  have ho := h.order (fun _ _ => ha.le) hm
  have ht := Ioc_subset_Icc_self hu
  have hp := hu.1
  have hp' := hm u ht
  have hi := h.infrared ha.le (fun _ _ => ⟨ha.le, le_rfl⟩) hm ht
  have start : b / 2 * u * M u ≤ P u + b * u * M u := by
    apply le_of_mul_le_mul_right _ hp'
    nlinarith only [hi, congrArg (b * u * ·) he, mul_nonneg (sq_nonneg b) (sq_nonneg u)]
  let H (C x : ℝ) := (P x + b * x * M x + C) / x ^ b
  let F (C x : ℝ) := (b * (1 - b) * M x ^ 3 / (x + M x ^ 2) - b * C / x) / x ^ b
  let A := (1 - b) * M u ^ 3
  have sub : Icc u L ⊆ Icc 0 L := Icc_subset_Icc_left hp.le
  have im : Ioo u L ⊆ Ioo 0 L := Ioo_subset_Ioo_left hp.le
  have hc (C : ℝ) : ContinuousOn (H C) (Icc u L) := by
    have hd := h.mass.mono sub
    have hP := h.flux.mono sub
    have dr := (continuous_rpow_const hb.le).continuousOn (s := Icc u L)
    exact ((hP.add ((continuousOn_const.mul continuousOn_id).mul hd)).add
      continuousOn_const).div dr (fun t hh => (rpow_pos_of_pos (hp.trans_le hh.1) b).ne')
  have up : MonotoneOn (H 0) (Icc u L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := F 0) (convex_Icc _ _) (hc 0)
    · rw [interior_Icc]
      exact fun t hh => (weighted_flux h (im hh) 0).hasDerivWithinAt
    · rw [interior_Icc]
      intro t hh
      have ht' := (im hh).1
      have htM := hm t (Ioo_subset_Icc_self (im hh))
      unfold F
      rw [mul_zero, zero_div, sub_zero]
      positivity
  have down : AntitoneOn (H A) (Icc u L) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := F A) (convex_Icc _ _) (hc A)
    · rw [interior_Icc]
      exact fun t hh => (weighted_flux h (im hh) A).hasDerivWithinAt
    · rw [interior_Icc]
      intro t hh
      have ht' := (im hh).1
      have hm' := Ioo_subset_Icc_self (im hh)
      have htM := hm t hm'
      have htu := ho.2 ht hm' hh.1.le
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply sub_nonpos.mpr
      unfold A
      rw [← mul_assoc, div_le_div_iff₀ (by positivity) ht']
      gcongr
      exact le_add_of_nonneg_right (sq_nonneg _)
  intro v hv
  have hu' : u ∈ Icc u L := ⟨le_rfl, hu.2⟩
  constructor
  · have e := up hu' hv hv.1
    dsimp [H] at e
    rw [add_zero, add_zero] at e
    exact le_trans (div_le_div_of_nonneg_right start (by positivity)) e
  · have hv' := hp.trans_le hv.1
    have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hb'.le) (by positivity)
    have hat : P u + b * u * M u + A ≤ u * M u := by
      unfold A
      nlinarith only [ho.1 u ht, congrArg ((1 - b) * M u * ·) he]
    exact le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hA) (by positivity))
      ((down hu' hv hv.1).trans (div_le_div_of_nonneg_right hat (by positivity)))

/-- The ultraviolet logarithmic slope r must miss the smaller
root b by a positive, hierarchy-dependent amount. -/
theorem LadderGap.slope_window {r : ℝ} (h : LadderGap (fun _ => b * (1 - b)) L B M P)
    (hb : 0 < b) (hb' : b < 1) (hm : ∀ t ∈ Icc 0 L, 0 < M t)
    (hu : u ∈ Ioc 0 L) (he : M u ^ 2 = u) (hr : P L = -r * L * M L) :
    b / 2 * (u / L) ≤ b - r ∧ (b - r) * ((u / L) ^ b) ^ 2 ≤ u / L := by
  have hl := h.cutoff
  have hp := hu.1
  have hm' := hm u (Ioc_subset_Icc_self hu)
  have hL : L ∈ Icc 0 L := ⟨hl.le, le_rfl⟩
  have hM := hm L hL
  have hc : 0 < b * (1 - b) := mul_pos hb (sub_pos.mpr hb')
  have ho := (h.order (fun _ _ => hc.le) hm).2 (Ioc_subset_Icc_self hu) hL hu.2
  have hf := h.flux_window hb hb' hm hu he
  have hu' : u ∈ Icc u L := ⟨le_rfl, hu.2⟩
  have hl' : L ∈ Icc u L := ⟨hu.2, le_rfl⟩
  have grow : u ^ b * M u ≤ L ^ b * M L := by
    let F (x : ℝ) := x ^ b / x ^ 2 * (P x + b * x * M x)
    have hg : MonotoneOn (fun x => x ^ b * M x) (Icc u L) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := F) (convex_Icc _ _)
      · exact (continuous_rpow_const hb.le).continuousOn.mul
          (h.mass.mono (Icc_subset_Icc_left hp.le))
      · rw [interior_Icc]
        intro x hx
        have hx' := hp.trans hx.1
        have dr := (hasDerivAt_id' x).rpow_const (p := b) (Or.inl hx'.ne')
        apply HasDerivAt.hasDerivWithinAt
        refine (dr.fun_mul (h.dm x ⟨hx', hx.2⟩)).congr_deriv ?_
        dsimp [F]
        rw [rpow_sub_one hx'.ne']
        field_simp
        ring
      · rw [interior_Icc]
        intro x hx
        have hx' := hp.trans hx.1
        have hn := lt_of_lt_of_le (by positivity) (hf x (Ioo_subset_Icc_self hx)).1
        have hz := (div_pos_iff_of_pos_right (by positivity)).mp hn
        exact mul_nonneg (by positivity) hz.le
    exact hg hu' hl' hu.2
  obtain ⟨ha, hz⟩ := hf L hl'
  rw [hr, show -r * L * M L + b * L * M L = (b - r) * L * M L by ring] at ha hz
  have huB := rpow_pos_of_pos hp b
  have hlB := rpow_pos_of_pos hl b
  have hbr : 0 < b - r := by
    have hf' := (div_pos_iff_of_pos_right hlB).mp (lt_of_lt_of_le (by positivity) ha)
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hf' hM.le) hl.le
  rw [div_le_div_iff₀ huB hlB] at ha
  rw [div_le_div_iff₀ hlB huB] at hz
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hl]
    apply le_of_mul_le_mul_right _ (mul_pos hM huB)
    calc
      _ = b / 2 * u * M L * u ^ b := by ring
      _ ≤ b / 2 * u * M u * L ^ b := by
        have hpow := rpow_le_rpow hp.le hu.2 hb.le
        gcongr
      _ ≤ (b - r) * L * M L * u ^ b := ha
      _ = _ := by ring
  · rw [div_rpow hp.le hl.le, div_pow, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hl]
    apply le_of_mul_le_mul_right _ hm'
    calc
      _ = (b - r) * L * u ^ b * (u ^ b * M u) := by ring
      _ ≤ (b - r) * L * u ^ b * (L ^ b * M L) := mul_le_mul_of_nonneg_left grow (by positivity)
      _ = (b - r) * L * M L * u ^ b * L ^ b := by ring
      _ ≤ u * M u * L ^ b * L ^ b := mul_le_mul_of_nonneg_right hz hlB.le
      _ = _ := by ring

end Zitter.MassScale
