/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundNucleus

/-!
# Identifying a point source from two magnetic probes
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E a b : ℝ} {V P Q F : ℝ → ℝ}

theorem shells_supported_zero (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (z : μ (Ioi 0) = 0) :
    EqOn (shells μ) (point (μ.real univ)) (Ioi 0) := by
  intro r hr
  have t : (fun R : ℝ≥0 => (max r (R : ℝ))⁻¹) =ᵐ[μ] fun _ => r⁻¹ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp z] with R h
    have e : R = 0 := le_antisymm (le_of_not_gt h) (by positivity)
    rw [e, NNReal.coe_zero, max_eq_left (mem_Ioi.mp hr).le]
  rw [shells, integral_congr_ae t, integral_const, smul_eq_mul, point, neg_div,
    div_eq_mul_inv]

/-- No charge off the origin is equivalent to point-Coulomb behavior.
Even a small positive portion at a nonzero radius precludes equality. -/
theorem shell_rigidity (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    (∃ a : ℝ, EqOn (shells μ) (point a) (Ioi 0)) ↔ μ (Ioi 0) = 0 := by
  constructor
  · rintro ⟨a, ep⟩
    have q (r : ℝ) (hr : 0 < r) : (∫ R, r / max r (R : ℝ) ∂μ) = a := by
      rw [← shell_charge, effective, ep hr, point]
      field_simp
    have i (r : ℝ) (hr : 0 < r) :
        Integrable (fun R : ℝ≥0 => r / max r (R : ℝ)) μ := by
      simpa only [div_eq_mul_inv] using (shell_int μ hr).const_mul r
    have lim (r : ℝ) (hr : 0 < r) : ∀ᵐ (R : ℝ≥0) ∂μ, (R : ℝ) ≤ r := by
      have t : 0 < 2 * r := by positivity
      have eq := (integral_eq_iff_of_ae_le (i r hr) (i (2 * r) t)
        (Eventually.of_forall (fun R => one_shell_le hr (by linarith) R))).mp
          ((q r hr).trans (q _ t).symm)
      filter_upwards [eq] with R h
      by_contra! hs
      change r / max r (R : ℝ) = 2 * r / max (2 * r) (R : ℝ) at h
      rw [max_eq_right hs.le] at h
      have hp := hr.trans hs
      rcases le_total (R : ℝ) (2 * r) with l | l
      · rw [max_eq_left l, div_self t.ne'] at h
        exact ((div_lt_one hp).mpr hs).ne h
      · rw [max_eq_right l] at h
        exact (div_lt_div_of_pos_right (by linarith : r < 2 * r) hp).ne h
    have allR : ∀ᵐ (R : ℝ≥0) ∂μ, ∀ n : ℕ, (R : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
      ae_all_iff.mpr (fun n => lim (1 / ((n : ℝ) + 1)) (by positivity))
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [allR] with R h
    intro hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr (mem_Ioi.mp hr))
    exact hn.not_ge (h n)
  · exact fun z => ⟨_, shells_supported_zero μ z⟩

theorem root_involution (ha : 0 < a) (hu : a < 1) : root (root a) = a := by
  rw [root, root_sq ha hu, sub_sub_cancel, Real.sqrt_sq ha.le]

theorem Radial.point_readout (h : Radial m E V P Q) (d : Regular P Q)
    (v : Source V) (p : ∀ r, 0 < r → 0 < P r) (hE : 0 < E) (he : E < m)
    (ha : 0 < a) (hu : a < 1) (ep : EqOn V (point a) (Ioi 0)) (hb : b ≠ 0) :
    readout m b V P Q = diracG a := by
  have hm := hE.trans he
  have e := h.energy_of_point d p hE he v ha hu ep
  have w : Radial m (m * root a) (point a) P Q := by
    rw [← e]
    constructor
    · intro r hr
      rw [← ep hr]
      exact h.upper r hr
    · intro r hr
      rw [← ep hr]
      exact h.lower r hr
  exact (h.readout_eq d (w.floor_localized d hm ha hu) hm hb).trans (w.ground_g d hm ha hu)

/-- The two-probe theorem. A charge distribution enters by its positive shell
measure. The nodeless sign, regular endpoints and Cartesian Dirac equation above
-m suffice. For the point magnetic probe, equality holds exactly when every
bit of electric charge is at radius zero. The dimensionless right side uses g alone. -/
theorem electron_two_probes (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (d : Regular P Q) (p : ∀ r, 0 < r → 0 < P r) :
    let g := readout m b (shells μ) P Q
    let H := hyperfine m (fun _ => 1) (spinor P Q spinUp)
    IsLeast (levels m (shells μ)) E ∧ 4 / 3 < g ∧ g < 2 ∧
    0 ≤ H ∧ H ≤ ceiling g ∧ (H = ceiling g ↔ μ (Ioi 0) = 0) := by
  obtain ⟨low, he, he', _, _, hg, hg', _, _, hn, _, hu, eq⟩ :=
    spherical_hyperfine μ hz hs hm ha hb h d p (F := fun _ => 1)
      measurable_const (fun _ _ => ⟨zero_le_one, le_rfl⟩)
  refine ⟨low, hg, hg', hn, hu, eq.trans ⟨fun e => (shell_rigidity μ).mp ⟨_, e⟩, ?_⟩⟩
  intro z
  have ep := shells_supported_zero μ z
  have za := (subcritical hz hs).1
  have q := h.radial.point_readout d (spherical_source μ).1 p (by linarith) he' hz za ep hb
  have x : inferred (diracG (μ.real univ)) = root (μ.real univ) := by
    unfold inferred diracG
    ring
  rw [q, x, root_involution hz za]
  exact ep

end Zitter.BoundElectron
