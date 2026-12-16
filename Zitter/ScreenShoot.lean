/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RunningGap
import Zitter.ScreenInitial

/-!
# Shooting to zero bare mass

Continue the regular initial solution until the upper part of the
kernel first vanishes. The mass stays positive as long as that part
is nonnegative. Neither the endpoint nor its ratio is prescribed.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {L S : ℝ} {W H M J : ℝ → ℝ}

private theorem first_vanish {a : ℝ} {Y : ℝ → ℝ} (cy : ContinuousOn Y (Icc a L))
    (ha : 0 < Y a) (hz : ∃ t ∈ Icc a L, Y t ≤ 0) :
    ∃ r ∈ Ioc a L, Y r = 0 ∧ ∀ t ∈ Ico a r, 0 < Y t := by
  have hc : IsCompact {t ∈ Icc a L | Y t ≤ 0} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le cy continuousOn_const)
      (fun _ hx => hx.1)
  obtain ⟨r, ⟨hr, he⟩, hs⟩ := hc.exists_isLeast hz
  have hp : a < r := hr.1.lt_of_ne (by rintro rfl; linarith)
  obtain ⟨t, ht, et⟩ := intermediate_value_Icc' hp.le (cy.mono (Icc_subset_Icc_right hr.2))
    (show (0 : ℝ) ∈ Icc (Y r) (Y a) from ⟨he, ha.le⟩)
  have e : r ≤ t := hs ⟨⟨ht.1, ht.2.trans hr.2⟩, et.le⟩
  refine ⟨r, ⟨hp, hr.2⟩, by rwa [le_antisymm e ht.2], ?_⟩
  exact fun u hu => lt_of_not_ge (fun h => hu.2.not_ge
    (hs ⟨⟨hu.1, hu.2.le.trans hr.2⟩, h⟩))

private theorem before_zero (cm : ContinuousOn M (Icc 0 L))
    (cj : ContinuousOn J (Icc 0 L))
    (dj : ∀ x ∈ Ioo 0 L, HasDerivAt J (x * M x / (x + M x ^ 2)) x)
    (hm : ∀ x ∈ Icc 0 1, 0 < M x) (hj : J 0 = 0)
    (hw : ∀ x ∈ Icc 0 L, 1 ≤ W x)
    (hy : ∀ x ∈ Icc 1 L, 0 ≤ screenSource W M J x) :
    ∀ x ∈ Icc 0 L, 0 < M x := by
  by_contra! bad
  obtain ⟨r, hr, he, hs⟩ := first_vanish cm (hm _ (left_mem_Icc.mpr zero_le_one)) bad
  have h1 : 1 ≤ r := le_of_not_ge (fun h => (hm r ⟨hr.1.le, h⟩).ne' he)
  have hc : Icc 0 r ⊆ Icc 0 L := Icc_subset_Icc_right hr.2
  have hp := screen_flux_pos hr.1 (cj.mono hc) (fun _ hx => dj _ ⟨hx.1, hx.2.trans_le hr.2⟩)
    (fun _ hx => hs _ (Ioo_subset_Ico_self hx)) hj
  have h2 := hy r ⟨h1, hr.2⟩
  have h3 := zero_lt_one.trans_le (hw r (Ioc_subset_Icc_self hr))
  have h4 := hr.1
  unfold screenSource at h2
  rw [he] at h2
  linarith [show 0 < 2.25 * J r / (W r * r) by positivity]

/-- A positive, zero-source solution exists for some finite cutoff
along every sufficiently long smooth screening law satisfying these bounds.
The logarithmic scale S merely specifies how far one may safely continue
the initial solution. The zero itself is selected by the equation. -/
theorem screen_shoot (hs : 86 ≤ S) (cw : ContinuousOn W (Icc 0 (exp S)))
    (ch : ContinuousOn H (Icc 0 (exp S)))
    (hw : ∀ x ∈ Icc 0 (exp S), 3 ≤ W x) (hi : ∀ x ∈ Icc 0 1, 100 ≤ W x)
    (hp : ∀ x ∈ Icc 0 (exp 86), 19.9 ≤ W x) (hu : W (exp S) ≤ 4.71)
    (dw : ∀ x ∈ Ioo 0 (exp S), HasDerivAt W (-H x / x) x)
    (hh : ∀ x ∈ Icc 0 (exp S), H x ∈ Icc 0 1)
    (ht : ∀ x ∈ Ioo 1 (exp S), 1 - 6 / x ≤ H x) :
    ∃ T ∈ Ioc 86 S, ∃ M J, RunningGap T W H M J ∧ M 0 = 1 := by
  have hs' : 0 ≤ S := by linarith
  have hl := one_le_exp hs'
  have h1 : Icc 0 1 ⊆ Icc 0 (exp S) := Icc_subset_Icc_right hl
  have h2 : Ioo 0 1 ⊆ Ioo 0 (exp S) := Ioo_subset_Ioo_right hl
  have h3 : Icc 1 (exp S) ⊆ Icc 0 (exp S) := Icc_subset_Icc_left zero_le_one
  have h4 : Ioo 1 (exp S) ⊆ Ioo 0 (exp S) := Ioo_subset_Ioo_left zero_le_one
  have hW (x : ℝ) (hx : x ∈ Icc 0 (exp S)) : 1 ≤ W x := by linarith [hw x hx]
  have wp (x : ℝ) (hx : x ∈ Icc 0 (exp S)) : 0 < W x := zero_lt_one.trans_le (hW x hx)
  have cd : ContinuousOn (screenWeight W H) (Icc 0 (exp S)) :=
    (continuousOn_const.mul (cw.sub ch)).div (cw.pow 2)
      (fun x hx => (sq_pos_of_pos (wp x hx)).ne')
  have hd (x : ℝ) (hx : x ∈ Icc 0 (exp S)) : |screenWeight W H x| ≤ 2.25 / W x := by
    have h := screen_weight_range (hW _ hx) (hh _ hx)
    rw [abs_of_nonneg h.1]
    exact h.2
  obtain ⟨M, J, cm, cj, hm, hj, low, _, dm, dj⟩ := screen_initial hl cd
    (fun x hx => (hd _ hx).trans ((div_le_iff₀ (wp _ hx)).mpr (by linarith [hw _ hx])))
    (fun x hx => (hd _ (h1 hx)).trans
      ((div_le_iff₀ (wp _ (h1 hx))).mpr (by linarith [hi _ hx])))
  have mi (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < M x := by linarith [low x hx]
  have weak (x : ℝ) (hx : x ∈ Icc 0 1) : 50 ≤ W x := by linarith [hi x hx]
  obtain ⟨_, jp, ha, hb, _⟩ := screen_ir cm.continuousOn cj.continuousOn
    (fun _ hx => dm _ (h2 hx)) (fun _ hx => dj _ (h2 hx)) mi hj hm.ge weak
    (fun _ hx => hh _ (Ioo_subset_Icc_self (h2 hx)))
  let Y := screenSource W M J
  have cy : ContinuousOn Y (Icc 1 (exp S)) :=
    cm.continuousOn.sub ((continuousOn_const.mul cj.continuousOn).div
      ((cw.mono h3).mul continuousOn_id)
      (fun x hx => (mul_pos (wp x (h3 hx)) (zero_lt_one.trans_le hx.1)).ne'))
  have y1 : 0 < Y 1 := by
    have e := wp _ (h1 (right_mem_Icc.mpr zero_le_one))
    have p := mi _ (right_mem_Icc.mpr zero_le_one)
    unfold Y screenSource
    field_simp
    linarith [mul_pos e p]
  have hz : ∃ x ∈ Icc 1 (exp S), Y x ≤ 0 := by
    by_contra! bad
    have pos := before_zero cm.continuousOn cj.continuousOn dj mi hj hW
      (fun x hx => (bad x hx).le)
    obtain ⟨_, _, p, _⟩ := screen_kernel hs' (cw.mono h3) cm.continuousOn cj.continuousOn
      (fun _ hx => hW _ (h3 hx)) (fun _ hx => ⟨hh _ (Ioo_subset_Icc_self (h4 hx)), ht _ hx⟩)
      (fun _ hx => dw _ (h4 hx)) (fun _ hx => dm _ (h4 hx)) (fun _ hx => dj _ (h4 hx))
      (fun _ hx => pos _ (h3 hx)) (hb.trans_eq hm) jp.le ha (bad _ (right_mem_Icc.mpr hl)).le
    have hh' : 4.71348682572 < W (exp S) := (p.bounds hs).1
    linarith
  obtain ⟨r, hr, he, before⟩ := first_vanish cy y1 hz
  have hY (x : ℝ) (hx : x ∈ Icc 1 r) : 0 ≤ Y x := by
    rcases hx.2.eq_or_lt with rfl | h
    · exact he.ge
    · exact (before x ⟨hx.1, h⟩).le
  let T := log r
  have hp' : 0 < r := zero_lt_one.trans hr.1
  have hT : exp T = r := exp_log hp'
  have lo : 0 ≤ T := log_nonneg hr.1.le
  have top : T ≤ S := exp_le_exp.mp (hT.trans_le hr.2)
  have cc : Icc 0 (exp T) ⊆ Icc 0 (exp S) := Icc_subset_Icc_right (exp_le_exp.mpr top)
  have oo : Ioo 0 (exp T) ⊆ Ioo 0 (exp S) := Ioo_subset_Ioo_right (exp_le_exp.mpr top)
  have pos := before_zero cm.continuousOn cj.continuousOn
    (fun _ hx => dj _ (oo hx)) mi hj (fun _ hx => hW _ (cc hx))
    (fun x hx => hY x (by rwa [hT] at hx))
  have g : RunningGap T W H M J := ⟨lo, cw.mono cc, fun _ hx => hW _ (cc hx), weak,
    fun _ hx _ => dw _ (oo hx), fun _ hx => hh _ (Ioo_subset_Icc_self (oo hx)),
    fun _ hx => ht _ ⟨hx.1, hx.2.trans_le (exp_le_exp.mpr top)⟩,
    cm.continuousOn, cj.continuousOn, pos, ⟨hm.ge, hb.trans_eq hm⟩, hj, by rw [hT]; exact he,
    fun _ hx _ => dm _ (oo hx), fun _ hx => dj _ (oo hx)⟩
  refine ⟨T, ⟨?_, top⟩, M, J, g, hm⟩
  by_contra! small
  exact running_gap_excluded (hp _ ⟨(exp_pos T).le, exp_le_exp.mpr small⟩) g

end Zitter.MassScale
