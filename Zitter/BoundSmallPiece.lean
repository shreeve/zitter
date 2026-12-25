/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFarTriangle
import Mathlib.MeasureTheory.Measure.Support

/-!
# Isolating a compact part of a source that is not a single shell
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

/-- Two points of the support lie in one bounded open interval. -/
theorem inner_piece (h : ∀ R, μ ≠ singleShell (μ.real univ) R) :
    ∃ H : ℝ≥0, 0 < (H : ℝ) ∧ 0 < (μ.restrict (Iio H)).real univ ∧
      ∀ R, ¬ ∀ᵐ x ∂μ.restrict (Iio H), x = R := by
  have c : ∀ R, ¬ ∀ᵐ x ∂μ, x = R := fun R p => h R (single_eq_of_ae μ p)
  have a : μ ≠ 0 := by
    intro e
    apply c 0
    simp [e]
  obtain ⟨x, hx⟩ := Measure.nonempty_support a
  obtain ⟨y, hy, d⟩ : ∃ y ∈ μ.support, y ≠ x := by
    by_contra! v
    apply c x
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy using v y hy
  obtain ⟨H, p⟩ := exists_gt (max x y)
  have k : x < H := (le_max_left _ _).trans_lt p
  have j : y < H := (le_max_right _ _).trans_lt p
  let β := μ.restrict (Iio H)
  have q : x ∈ β.support :=
    Measure.interior_inter_support ⟨by rw [isOpen_Iio.interior_eq]; exact k, hx⟩
  have u : y ∈ β.support :=
    Measure.interior_inter_support ⟨by rw [isOpen_Iio.interior_eq]; exact j, hy⟩
  have n : β ≠ 0 := Measure.nonempty_support_iff.mp ⟨_, q⟩
  let : NeZero β := ⟨n⟩
  refine ⟨H, NNReal.coe_pos.mpr (lt_of_le_of_lt (show 0 ≤ x from bot_le) k),
    measureReal_univ_pos (μ := β), ?_⟩
  intro R hr
  have g : β.support ⊆ {R} := Measure.support_subset_of_isClosed isClosed_singleton hr
  exact d ((mem_singleton_iff.mp (g u)).trans (mem_singleton_iff.mp (g q)).symm)

variable {M ε : ℝ}

/-- The part can be made arbitrarily small in charge and can be
replaced anywhere up to H while respecting both strict budgets. -/
theorem small_piece (h : ∀ R, μ ≠ singleShell (μ.real univ) R)
    (p : nuclearSecond μ < M) (k : 0 < ε) :
    ∃ (ω β : Measure ℝ≥0) (H : ℝ≥0), IsFiniteMeasure ω ∧ IsFiniteMeasure β ∧
      μ = ω + β ∧ 0 < (H : ℝ) ∧ 0 < β.real univ ∧ β.real univ < ε ∧
      nuclearSecond μ + β.real univ * (H : ℝ) ^ 2 < M ∧
      (∀ᵐ x ∂β, x < H) ∧ ∀ R, β ≠ singleShell (β.real univ) R := by
  obtain ⟨H, v, u, c⟩ := inner_piece h
  let ν := μ.restrict (Iio H)
  have a : 0 < ν.real univ := u
  let b := min ε ((M - nuclearSecond μ) / (H : ℝ) ^ 2)
  have i : 0 < b := lt_min k (div_pos (sub_pos.mpr p) (by positivity))
  obtain ⟨t, ht, j⟩ := (small_fraction.and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t < b / ν.real univ from
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos i a)))).exists
  let β := ENNReal.ofReal t • ν
  let ω := ENNReal.ofReal (1 - t) • ν + μ.restrict (Iio H)ᶜ
  have f : IsFiniteMeasure β := ν.smul_finite ENNReal.ofReal_ne_top
  have g : IsFiniteMeasure ω := by
    have := ν.smul_finite (c := ENNReal.ofReal (1 - t)) ENNReal.ofReal_ne_top
    unfold ω
    infer_instance
  have e : μ = ω + β := by
    rw [show ω + β = (ENNReal.ofReal (1 - t) + ENNReal.ofReal t) • ν +
        μ.restrict (Iio H)ᶜ by rw [add_smul]; unfold ω β; ac_rfl,
      ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1.le, sub_add_cancel, ENNReal.ofReal_one,
      one_smul, Measure.restrict_add_restrict_compl measurableSet_Iio]
  have y : β.real univ = t * ν.real univ := by
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht.1.le]
    rfl
  have w : β.real univ < b := y.trans_lt ((lt_div_iff₀ a).mp j)
  have z := lt_min_iff.mp w
  have n := (lt_div_iff₀ (show 0 < (H : ℝ) ^ 2 by positivity)).mp z.2
  refine ⟨ω, β, H, g, f, e, v, y.symm ▸ mul_pos ht.1 a, z.1,
    by linarith only [n], ?_, ?_⟩
  · exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Iio) _
  intro R hR
  apply c R
  change ∀ᵐ x ∂ν, x = R
  rw [← Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr ht.1).ne']
  change ∀ᵐ x ∂β, x = R
  rw [hR]
  simp [ae_iff, singleShell]

end Zitter.BoundElectron
