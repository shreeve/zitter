/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundMagneticSupport

/-!
# From enclosed charge to the order of magnetic moments
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m B r s : ℝ}

/-- Gauss comparison on just the interval being tested, allowing atoms
at either endpoint. The right endpoint need not be tested. -/
theorem enclosed_interval (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p : 0 < r) (i : r ≤ s)
    (h : ∀ A : ℝ≥0, r ≤ (A : ℝ) → (A : ℝ) < s → μ (Iic A) ≤ ν (Iic A)) :
    shells ν r - shells μ r ≤ shells ν s - shells μ s := by
  have q := p.trans_le i
  let F := fun R : ℝ≥0 => (max r (R : ℝ))⁻¹ - (max s (R : ℝ))⁻¹
  have n (R : ℝ≥0) : 0 ≤ F R := sub_nonneg.mpr
    (inv_anti₀ (p.trans_le (le_max_left _ _)) (max_le_max i le_rfl))
  have y (t : ℝ) (ht : 0 < t) : μ {R | t ≤ F R} ≤ ν {R | t ≤ F R} := by
    let A := {R | t ≤ F R}
    have b (R : ℝ≥0) (a : R ∈ A) : (R : ℝ) < s := by
      by_contra! u
      change t ≤ F R at a
      rw [show F R = 0 by unfold F; rw [max_eq_right u, max_eq_right (i.trans u), sub_self]] at a
      exact ht.not_ge a
    have d : BddAbove A := ⟨s.toNNReal, fun R a => by
      change (R : ℝ) ≤ s.toNNReal
      rw [Real.coe_toNNReal _ q.le]
      exact (b _ a).le⟩
    have c : IsClosed A := by
      have e (R : ℝ≥0) : max r (R : ℝ) ≠ 0 := (p.trans_le (le_max_left _ _)).ne'
      have k (R : ℝ≥0) : max s (R : ℝ) ≠ 0 := (q.trans_le (le_max_left _ _)).ne'
      apply isClosed_le continuous_const
      unfold F
      fun_prop
    rcases A.eq_empty_or_nonempty with a|a
    · change μ A ≤ ν A
      simp [a]
    have g := c.csSup_mem a d
    have v := b _ g
    have z : A = Iic (sSup A) := by
      refine Subset.antisymm (fun _ x => le_csSup d x) ?_
      intro R k
      have x : (R : ℝ) ≤ sSup A := k
      apply le_trans (show t ≤ F (sSup A) from g)
      unfold F
      rw [max_eq_left v.le, max_eq_left (x.trans v.le)]
      exact sub_le_sub (inv_anti₀ (p.trans_le (le_max_left _ _))
        (max_le_max le_rfl x)) le_rfl
    change μ A ≤ ν A
    rw [z]
    have rA : r.toNNReal ∈ A := by
      apply le_trans (show t ≤ F (sSup A) from g)
      unfold F
      rw [Real.coe_toNNReal _ p.le, max_self, max_eq_left v.le, max_eq_left i]
      exact sub_le_sub (inv_anti₀ p (le_max_left _ _)) le_rfl
    have ra : r ≤ (sSup A : ℝ≥0) := by
      have : (r.toNNReal : ℝ) ≤ sSup A := le_csSup d rA
      rwa [Real.coe_toNNReal _ p.le] at this
    exact h _ ra v
  have a : Integrable F μ := (shell_int μ p).sub (shell_int μ q)
  have b : Integrable F ν := (shell_int ν p).sub (shell_int ν q)
  have v : (∫ R, F R ∂μ) ≤ ∫ R, F R ∂ν := by
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg n)).mp
    rw [ofReal_integral_eq_lintegral_ofReal a (Eventually.of_forall n),
      ofReal_integral_eq_lintegral_ofReal b (Eventually.of_forall n),
      lintegral_eq_lintegral_meas_le μ (Eventually.of_forall n) a.aemeasurable,
      lintegral_eq_lintegral_meas_le ν (Eventually.of_forall n) b.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using y t ht
  unfold F at v
  rw [integral_sub (shell_int μ p) (shell_int μ q),
    integral_sub (shell_int ν p) (shell_int ν q)] at v
  simp only [shells]
  linarith only [v]

/-- Under positive spherical charge, comparing the potential increments
on all intervals is equivalent to comparing all enclosed charges. -/
theorem enclosed_potential (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A : ℝ≥0, μ (Iic A) ≤ ν (Iic A)) :
    MonotoneOn (fun r => shells ν r - shells μ r) (Ioi 0) := by
  intro r hr s _ i
  exact enclosed_interval μ ν hr i (fun A _ _ => h A)

/-- Moving positive charge outwards in the sense of all enclosed charges
strictly increases the static electron g factor, except for identical sources. -/
theorem enclosed_magnetic (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : 0 < m) (hB : B ≠ 0)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (hz' : 0 < ν.real univ) (hu' : ν.real univ < 1)
    (h : ∀ A : ℝ≥0, ν (Iic A) ≤ μ (Iic A)) :
    magneticG μ B m ≤ magneticG ν B m ∧ (magneticG μ B m = magneticG ν B m ↔ μ = ν) := by
  refine spherical_magnetic_compare μ ν hm hB hz hu hz' hu' ?_
  intro x y hx i v
  have t : shells μ x - shells ν x ≤ shells μ y - shells ν y :=
    enclosed_potential ν μ h hx (hx.trans_le i) i
  linarith only [t, v]

end Zitter.BoundElectron
