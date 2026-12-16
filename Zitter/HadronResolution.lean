/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HadronFirst

/-!
# How much can two extra moments buy?

Keep the same assumed threshold x ≤ 1 in both tests. With the 2018 KNT
central values and independent one-error intervals in HadronTest,
uniform rescaling alone spans nearly all of the allowed variation.
This is a deterministic comparison of the information in two sets of
constraints. It is not an error model for the underlying experiment.
-/

noncomputable section
namespace Zitter.Hadronic
open Set Real MeasureTheory

/-- A threshold-compatible spectrum in all three input intervals.
The definition records the set of resulting predictions in 10⁻¹². -/
def threeResponses : Set ℝ :=
  {v | ∃ ν : Measure ℝ, (∀ᵐ x ∂ν, x ∈ Ioc (0 : ℝ) 1) ∧
    (∫ x, x ∂ν) ∈ Icc (0.000715 : ℝ) 0.0007202 ∧
    (∫ x, x ^ 2 ∂ν) ∈ Icc (0.00011581 : ℝ) 0.00011707 ∧
    (∫ x, x ^ 3 ∂ν) ∈ Icc (0.00003012 : ℝ) 0.00003070 ∧ prediction ν = v}

theorem three_subset : threeResponses ⊆ firstResponses := by
  rintro _ ⟨ν,h,p,_,_,rfl⟩
  exact ⟨ν,h,p,rfl⟩

theorem three_bounds : threeResponses ⊆ Icc (1.85517 : ℝ) 1.86867 := by
  rintro _ ⟨ν,h,p,q,r,rfl⟩
  exact electron_box measurable_id (h.mono fun _ ht => ht.1) p q r

/-- Even with all quoted errors allowed, no spectrum in the three-moment
box can reproduce the threshold minimum from the first interval alone. -/
theorem threshold_excluded : sInf firstResponses ∉ threeResponses := by
  intro h
  exact first_minimum.2.2.not_ge (three_bounds h).1

/-- The published central triple is realized strictly above threshold
by a positive spectrum with two finite masses. -/
theorem central_spectrum :
    ∃ ν : Measure ℝ, (∀ᵐ x ∂ν, x ∈ Ioo (0 : ℝ) 1) ∧
      (∫ x, x ∂ν) = 0.0007176 ∧ (∫ x, x ^ 2 ∂ν) = 0.00011644 ∧
      (∫ x, x ^ 3 ∂ν) = 0.00003041 := by
  let y : ℝ := 1/10
  let z : ℝ := 9383/22340
  let u : ℝ := 1291241/223406250
  let v : ℝ := 1393668613/4192441687500
  let atom (x w : ℝ) := ENNReal.ofReal w • Measure.dirac x
  have i (f : ℝ → ℝ) (x w : ℝ) : Integrable f (atom x w) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have eq (f : ℝ → ℝ) :
      (∫ x, f x ∂(atom y u + atom z v)) = u*f y + v*f z := by
    rw [integral_add_measure (i _ _ _) (i _ _ _)]
    simp [atom, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num [u] : 0 ≤ u),
      ENNReal.toReal_ofReal (by norm_num [v] : 0 ≤ v)]
  refine ⟨atom y u + atom z v, ae_add_measure_iff.mpr ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · exact Measure.ae_smul_measure (by norm_num [y]) _
  · exact Measure.ae_smul_measure (by norm_num [z]) _
  all_goals rw [eq]; norm_num [y,z,u,v]

variable {ν : Measure ℝ}

/-- The interval of normalizations which preserves all three experimental
intervals around any admissible central spectrum. -/
theorem normalization_band (h : ∀ᵐ x ∂ν, x ∈ Ioc (0 : ℝ) 1)
    (e0 : (∫ x, x ∂ν) = 0.0007176) (e1 : (∫ x, x ^ 2 ∂ν) = 0.00011644)
    (e2 : (∫ x, x ^ 3 ∂ν) = 0.00003041)
    {s : ℝ} (hs : s ∈ Icc (275 / 276 : ℝ) (277 / 276)) :
    s * prediction ν ∈ threeResponses := by
  have p : 0 ≤ s := by linarith [hs.1]
  have e (f : ℝ → ℝ) :
      (∫ x, f x ∂(ENNReal.ofReal s • ν)) = s * ∫ x, f x ∂ν := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal p, smul_eq_mul]
  refine ⟨ENNReal.ofReal s • ν, Measure.ae_smul_measure h _, ?_, ?_, ?_, ?_⟩
  · rw [e, e0]; constructor <;> linarith [hs.1,hs.2]
  · rw [e, e1]; constructor <;> linarith [hs.1,hs.2]
  · rw [e, e2]; constructor <;> linarith [hs.1,hs.2]
  unfold prediction dispersive
  rw [e]
  ring

/-- A witness pair differing only in normalization, with separation
that cannot be removed by tightening a bound on the spectral shape. -/
theorem normalization_floor :
    ∃ v : ℝ, 275 / 276 * v ∈ threeResponses ∧ 277 / 276 * v ∈ threeResponses ∧
      0.01349218 < 277 / 276 * v - 275 / 276 * v := by
  obtain ⟨ν,h,e0,e1,e2⟩ := central_spectrum
  have s {k : ℝ} (hk : k ∈ Icc (275 / 276 : ℝ) (277 / 276)) :=
    normalization_band (h.mono fun _ t => Ioo_subset_Ioc_self t) e0 e1 e2 hk
  refine ⟨prediction ν, s (by norm_num [mem_Icc]), s (by norm_num [mem_Icc]), ?_⟩
  have a : prediction ν ∈ Icc 1.8619212 1.8619229 :=
    electron_central measurable_id (h.mono fun _ ht => ht.1) e0 e1 e2
  linarith [a.1]

/-- Width with all three independent intervals and the same threshold. -/
theorem three_width :
    sSup threeResponses - sInf threeResponses ∈ Ioc (0.01349218 : ℝ) 0.0135 := by
  obtain ⟨v,h,k,d⟩ := normalization_floor
  have ne : threeResponses.Nonempty := ⟨_,h⟩
  have u := bddAbove_Icc.mono three_bounds
  have l := bddBelow_Icc.mono three_bounds
  constructor
  · exact d.trans_le (sub_le_sub (le_csSup u k) (csInf_le l h))
  have a : sSup threeResponses ≤ 1.86867 := csSup_le ne fun _ t => (three_bounds t).2
  have b : 1.85517 ≤ sInf threeResponses := le_csInf ne fun _ t => (three_bounds t).1
  linarith

/-- Under the same cutoff and frozen external constants, adding the
two quoted intervals to the first shrinks the smallest possible
covering interval by between 1.37% and 1.45%. -/
theorem extra_moments_gain :
    1 - (sSup threeResponses - sInf threeResponses) /
      (sSup firstResponses - sInf firstResponses) ∈ Ioo (0.0137 : ℝ) 0.0145 := by
  obtain ⟨l,u⟩ := first_width
  obtain ⟨a,b⟩ := three_width
  have h : 0 < sSup firstResponses - sInf firstResponses := by linarith
  constructor
  · rw [lt_sub_comm, div_lt_iff₀ h]
    linarith
  rw [sub_lt_comm, lt_div_iff₀ h]
  linarith

/-- Upper limit on the improvement in the *full width* in units of
the 2023 trap uncertainty 0.13 × 10⁻¹² on the total ratio g/2. -/
theorem gain_vs_trap :
    (sSup firstResponses - sInf firstResponses) -
      (sSup threeResponses - sInf threeResponses) < 0.00153 * 0.13 := by
  linarith [first_width.2, three_width.1]

end Zitter.Hadronic
