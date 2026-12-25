/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDipole

/-!
# A dimensionless Zeeman-to-hyperfine inequality with a sharp equality case
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Dimensionless electronic magnetic-dipole factor. The convention makes the
point-source result (Z alpha)^3/[gamma (2 gamma - 1)]. This is distinct from
an experimental splitting, which also involves the nuclear spin and moment. -/
def hyperfine (m : ℝ) (F : ℝ → ℝ) (ψ : Position → Column) :=
  (3 / (4 * m ^ 2)) * dipole F ψ

/-- The sharp envelope, using only the positive Dirac magnetic factor g.
Its comparison domain is 4/3 < g < 2. -/
def ceiling (g : ℝ) :=
  root (inferred g) ^ 3 / (inferred g * (2 * inferred g - 1))

variable {m E a b : ℝ} {V P Q F : ℝ → ℝ}

theorem shells_vanish (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (shells μ) atTop (𝓝 0) := by
  have hl : Tendsto (fun r : ℝ => -(∫ _ : ℝ≥0, r⁻¹ ∂μ)) atTop (𝓝 0) := by
    simp only [integral_const, smul_eq_mul]
    simpa only [mul_zero, neg_zero] using
      (tendsto_inv_atTop_zero.const_mul (μ.real univ)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [shells, neg_le_neg_iff]
    exact integral_mono (shell_int μ hr) (integrable_const _) fun R =>
      inv_anti₀ hr (le_max_left _ _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (spherical_source μ).1.nonpos hr

theorem shifted_zero (t : Tendsto V atTop (𝓝 0)) (a c : ℝ)
    (e : ∀ r, 0 < r → V r = point a r + c) :
    EqOn V (point a) (Ioi 0) ∧ c = 0 := by
  have p : Tendsto (point a) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := -a)).div_atTop tendsto_id
  have q : Tendsto V atTop (𝓝 c) := by
      have j := p.add_const c
      rw [zero_add] at j
      exact j.congr' (by filter_upwards [eventually_gt_atTop 0] with r hr using (e r hr).symm)
  have z := tendsto_nhds_unique q t
  exact ⟨fun r hr => by rw [e _ hr, z, add_zero], z⟩

theorem scale_limit (hm : 0 < m) (g : ℝ) :
    3 / (4 * m ^ 2) * ((2 / 3) * contactLimit m (inferred g)) = ceiling g := by
  rw [contactLimit, ceiling]
  rw [div_eq_mul_inv (2 * _ * _), div_eq_mul_inv (_ ^ 3)]
  field_simp
  ring

/-- No positive-upper-component state in this attractive Coulomb field can
have a different energy from the ground state. -/
theorem Radial.energy_of_point (h : Radial m E V P Q) (d : Regular P Q)
    (p : ∀ r, 0 < r → 0 < P r) (hE : 0 < E) (he : E < m)
    (v : Source V) (ha : 0 < a) (hu : a < 1)
    (ep : EqOn V (point a) (Ioi 0)) : E = m * root a := by
  have hm := hE.trans he
  have hv (s : ℝ) (hs : 0 < s) : point a s ≤ V s ∧ V s ≤ 0 :=
    ⟨(ep hs).ge, v.nonpos hs⟩
  have le := h.lower_bound d ha hu ((neg_lt_zero.mpr hm).trans hE) hv
  have b := ground_regular hm ha hu
  have l := (d.leftP.mul b.leftQ).sub (d.leftQ.mul b.leftP)
  have r := (d.rightP.mul b.rightQ).sub (d.rightQ.mul b.rightP)
  have pos (s : ℝ) (hs : 0 < s) : 0 < P s * ground m a s + Q s * small m a s :=
    add_pos_of_pos_of_nonneg (mul_pos (p s hs) (ground_pos m a hs))
      (mul_nonneg (h.lower_lt_upper d v p hE he hs).1
        (mul_pos (ratio_pos ha) (ground_pos m a hs)).le)
  have z := vanish_of_decreasing (by simpa using l) (by simpa using r)
    (fun s hs => h.wronskian (ground_radial m ha hu) (r := s) hs)
    (fun s hs => mul_nonpos_of_nonpos_of_nonneg (by linarith [ep hs]) (pos s hs).le)
  have w := (mul_eq_zero.mp (z 1 one_pos).2).resolve_right (pos 1 one_pos).ne'
  linarith [ep (mem_Ioi.mpr (show (0 : ℝ) < 1 by norm_num))]

/-- The electronic hyperfine factor is bounded by a function of g alone.
F is the relative magnetic dipole profile. Equality for a point magnetic probe
identifies the Coulomb electric field when the potential is zero at infinity. -/
theorem zeeman_hyperfine (h : Eigen m E V (spinor P Q spinUp)) (d : Regular P Q)
    (l : Localized P Q) (v : Source V) (c : ConcaveOn ℝ (Ioi 0) (effective V))
    (t : Tendsto V atTop (𝓝 0)) (p : ∀ r, 0 < r → 0 < P r)
    (hE : 0 < E) (he : E < m) (hb : b ≠ 0) (hg : 4 / 3 < readout m b V P Q)
    (fm : Measurable F) (hf : ∀ r, 0 < r → 0 ≤ F r ∧ F r ≤ 1) :
    let g := readout m b V P Q
    let ψ := spinor P Q spinUp
    g < 2 ∧ Integrable (dipoleDensity F ψ) ∧
    0 ≤ hyperfine m F ψ ∧ hyperfine m F ψ ≤ hyperfine m (fun _ => 1) ψ ∧
    hyperfine m (fun _ => 1) ψ ≤ ceiling g ∧
    (hyperfine m (fun _ => 1) ψ = ceiling g ↔
      EqOn V (point (root (inferred g))) (Ioi 0)) := by
  have a := h.radial
  have hm := hE.trans he
  have w := magnetism_limits_contact h d l v c p hE he hb hg
  dsimp only at w ⊢
  have f := (a.flow_order d v c p hE he).2
  have eq := a.inferred_mean d l hm hb
  have hi := a.inverse_int d l hm p f (by rw [← eq]; exact w.1) (n := 2) le_rfl
  have nn (r : ℝ) (hr : 0 < r) : 0 ≤ flow P Q r :=
    mul_nonneg (mul_nonneg zero_le_two (p r hr).le) (a.lower_lt_upper d v p hE he hr).1
  have j := a.probe_compare d l hi nn fm hf
  have z : 0 < 3 / (4 * m ^ 2) := by positivity
  have u : 0 < inferred (readout m b V P Q) := by linarith [w.1]
  have o := w.2.1
  refine ⟨by unfold inferred at o; linarith, j.1, mul_nonneg z.le j.2.1,
    mul_le_mul_of_nonneg_left j.2.2 z.le, ?_, ?_⟩
  · rw [hyperfine, (a.point_probe hi).2, ← scale_limit hm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w.2.2.1 (by norm_num)) z.le
  · rw [hyperfine, (a.point_probe hi).2, ← scale_limit hm, mul_right_inj' z.ne',
      mul_right_inj' (by norm_num : (2 / 3 : ℝ) ≠ 0), w.2.2.2]
    constructor
    · exact fun e => (shifted_zero t _ _ e).1
    · intro ep r hr
      have e := a.energy_of_point d p hE he v (root_pos u o) (root_lt_one u o) ep
      have eq' : root (root (inferred (readout m b V P Q))) =
          inferred (readout m b V P Q) := by
        rw [root, root_sq u o, sub_sub_cancel, Real.sqrt_sq u.le]
      rw [eq'] at e
      rw [ep hr, sub_eq_zero.mpr e, add_zero]

end Zitter.BoundElectron
