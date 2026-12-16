/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StressEnvelope

/-!
# Localizing a nonzero continuous signal with a bounded window

Any neighborhood of a point of nonvanishing admits a smooth
compact window in [0,1] with nonzero response. The same argument
covers both space and spacetime.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {n : ℕ} {u : Fin n → ℝ} {S : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}

theorem localized_signal (h : Continuous f) (nz : f u ≠ 0) (hs : S ∈ 𝓝 u) :
    ∃ b : ContDiffBump u, tsupport b ⊆ S ∧ (∫ y, b y * f y) ≠ 0 := by
  have p : {y | 0 < f u * f y} ∈ 𝓝 u :=
    (continuous_const.mul h).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (mul_self_pos.mpr nz))
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hs p)
  let b : ContDiffBump u := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have supp : tsupport b ⊆ S ∩ {y | 0 < f u * f y} := by rwa [b.tsupport_eq]
  refine ⟨b, supp.trans inter_subset_left, ?_⟩
  have c : Continuous (fun y => f u * (b y * f y)) := continuous_const.mul (b.continuous.mul h)
  have pos : 0 < ∫ y, f u * (b y * f y) := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x := u) c
      (c.integrable_of_hasCompactSupport b.hasCompactSupport.mul_right.mul_left)
    · intro y
      change 0 ≤ f u * (b y * f y)
      rw [mul_left_comm]
      by_cases hy : y ∈ tsupport b
      · exact mul_nonneg b.nonneg (show 0 < f u * f y from (supp hy).2).le
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    · simp [b.eventuallyEq_one.eq_of_nhds, nz]
  rw [integral_const_mul] at pos
  exact right_ne_zero_of_mul pos.ne'

/-- Move all derivatives onto the known weight. The field and the
divergence need no control at infinity. -/
theorem compact_divergence_pairing {F : Fin n → (Fin n → ℝ) → ℝ}
    {b : (Fin n → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ 1 (F i))
    (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b)
    (div : ∀ x, ∑ i, fderiv ℝ (F i) x (Pi.single i 1) = f x) :
    (∫ x, b x * f x) = -∑ i, ∫ x, fderiv ℝ b x (Pi.single i 1) * F i x := by
  have prod {v w : (Fin n → ℝ) → ℝ} (hv : HasCompactSupport v) (cv : Continuous v)
      (cw : Continuous w) : Integrable (fun x => v x * w x) :=
    (cv.mul cw).integrable_of_hasCompactSupport hv.mul_right
  have der {w : (Fin n → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (i : Fin n) :
      Continuous (fun x => fderiv ℝ w x (Pi.single i 1)) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ (i) := prod hc hb.continuous (der (hf i) i)
  have h₂ (i) := prod (hc.fderiv_apply ℝ _) (der hb i) (hf i).continuous
  have h (i) : (∫ x, b x * fderiv ℝ (F i) x (Pi.single i 1)) =
      -∫ x, fderiv ℝ b x (Pi.single i 1) * F i x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := b) (g := F i)
      (v := Pi.single i 1) (h₂ i) (h₁ i) (prod hc hb.continuous (hf i).continuous)
      (fun x _ => hb.differentiable one_ne_zero x)
      (fun x _ => (hf i).differentiable one_ne_zero x)
  simp_rw [← div, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => h₁ i)]
  simp_rw [h, Finset.sum_neg_distrib]

end Zitter.SelfField
