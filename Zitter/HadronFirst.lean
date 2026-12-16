/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HadronTest

/-!
# The one-moment benchmark, with an explicit threshold

Compare Bell and de Rafael's bound with the three-moment test. For this
comparison only, impose x = u₀/u ≤ 1 on both classes, using u₀ = 4mπ² as
an actual lower cutoff on spectral mass squared. All remaining inputs
are exactly those of HadronTest. The quoted errors are intervals.
-/

noncomputable section
namespace Zitter.Hadronic
open Set Real MeasureTheory Filter Topology

theorem weight_decreasing {y z : ℝ} (hy : 0 ≤ y) (hz : y ≤ z) :
    weight z ≤ weight y := by
  apply setIntegral_mono_on (weight_int (hy.trans hz)) (weight_int hy) measurableSet_Ioo
  intro r hr
  exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr hr.2.le))
    (den_pos' hy hr) (add_le_add_right (mul_le_mul_of_nonneg_right hz (sq_nonneg r)) _)

/-- One inverse moment and a lower threshold on the spectral mass.
The leading dispersive HVP formula is the physical input. -/
theorem bell_de_rafael {X : Type*} [MeasurableSpace X] {ν : Measure X} {x : X → ℝ}
    {α b M : ℝ} (hα : 0 ≤ α) (hb : 0 < b) (hM : 0 < M)
    (meas : Measurable x) (hs : ∀ᵐ t ∂ν, x t ∈ Ioc (0 : ℝ) 1)
    (e : (∫ t, x t ∂ν) = M) :
    dispersive ν x α b ∈ Icc (α*b*M/(3*π)*weight b) (α*b*M/(3*π)) := by
  have ix : Integrable x ν :=
    Integrable.of_integral_ne_zero (e.trans_ne hM.ne')
  let F (t : X) := x t * weight (b*x t)
  have bounds : ∀ᵐ t ∂ν, x t * weight b ≤ F t ∧ F t ≤ x t := by
    filter_upwards [hs] with t ht
    have hy := mul_pos hb ht.1
    exact ⟨mul_le_mul_of_nonneg_left
      (weight_decreasing hy.le (mul_le_of_le_one_right hb.le ht.2)) ht.1.le,
      mul_le_of_le_one_right ht.1.le (weight_range hy.le).2⟩
  have i : Integrable F ν := by
    have m := meas.mul (weight_measurable.measurable.comp (meas.const_mul b))
    refine ix.mono' m.aestronglyMeasurable ?_
    filter_upwards [hs, bounds] with t ht h
    have u := mul_nonneg ht.1.le (weight_range (mul_pos hb ht.1).le).1
    rw [Real.norm_eq_abs, abs_of_nonneg u]
    exact h.2
  have j := integral_mono_ae (ix.mul_const (weight b)) i (bounds.mono fun _ h => h.1)
  have k := integral_mono_ae i ix (bounds.mono fun _ h => h.2)
  rw [integral_mul_const, e] at j
  rw [e] at k
  have eq : (fun t => VectorMoment.moment (1/(b*x t))) =ᵐ[ν] fun t => 2*b/3 * F t := by
    filter_upwards [hs] with t ht
    have u := ht.1
    unfold F
    rw [weight_moment (mul_pos hb u)]
    field_simp
  rw [dispersive, integral_congr_ae eq, integral_const_mul]
  have h : 0 ≤ α/(2*π)*(2*b/3) := by positivity
  constructor
  · rw [← mul_assoc (α/(2*π))]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left j h)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left k h).trans_eq (by ring)

/-- Electron prediction in units of 10⁻¹², using the inverse mass
coordinate x itself as integration variable. -/
def prediction (ν : Measure ℝ) :=
  10^12 * dispersive ν id (1/137.035999206) electronB

/-- Possible predictions using just the first published interval and
the threshold. Spectra may contain atoms. -/
def firstResponses : Set ℝ :=
  {v | ∃ ν : Measure ℝ, (∀ᵐ x ∂ν, x ∈ Ioc (0 : ℝ) 1) ∧
    (∫ x, x ∂ν) ∈ Icc (0.000715 : ℝ) 0.0007202 ∧ prediction ν = v}

/-- Upper and lower bounds for the first-moment box. -/
theorem first_bounds : firstResponses ⊆ Icc
    (electronScale * 0.000715 * weight electronB) (electronScale * 0.0007202) := by
  rintro v ⟨ν,hs,h,rfl⟩
  obtain ⟨l,u⟩ := bell_de_rafael (by norm_num : (0 : ℝ) ≤ 1/137.035999206)
    electronB_pos (by linarith [h.1] : 0 < ∫ x, x ∂ν) measurable_id hs rfl
  have s : 0 < electronScale := by linarith [scale_range.1]
  unfold prediction
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 s.le)
      (weight_range electronB_pos.le).1) ?_
    exact le_trans (le_of_eq (by unfold electronScale; ring))
      (mul_le_mul_of_nonneg_left l (by norm_num : (0 : ℝ) ≤ 10^12))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.2 s.le)
  exact (mul_le_mul_of_nonneg_left u (by norm_num : (0 : ℝ) ≤ 10^12)).trans_eq
    (by unfold electronScale; ring)

private theorem one_atom {t M : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hM : M ∈ Icc (0.000715 : ℝ) 0.0007202) :
    electronScale * M * weight (electronB*t) ∈ firstResponses := by
  have p := ht.1
  have h : 0 < M := by linarith [hM.1]
  let ν := ENNReal.ofReal (M/t) • Measure.dirac t
  have e (f : ℝ → ℝ) : (∫ x, f x ∂ν) = M/t * f t := by
    simp [ν, integral_smul_measure, ENNReal.toReal_ofReal (div_pos h p).le]
  refine ⟨ν, Measure.ae_smul_measure (by simpa using ht) _, ?_, ?_⟩
  · rw [e, div_mul_cancel₀ _ p.ne']
    exact hM
  rw [prediction, dispersive, e, id_eq, weight_moment (mul_pos electronB_pos p)]
  have z := electronB_pos
  unfold electronScale
  field_simp

/-- With only the first interval, the lower endpoint occurs at threshold.
The upper endpoint is approached by sending a single mass to infinity. -/
theorem first_extremes :
    IsLeast firstResponses (electronScale * 0.000715 * weight electronB) ∧
    IsLUB firstResponses (electronScale * 0.0007202) := by
  refine ⟨⟨?_,fun _ h => (first_bounds h).1⟩,fun _ h => (first_bounds h).2,?_⟩
  · simpa only [mul_one] using one_atom (t := 1) (M := 0.000715)
      (by norm_num [mem_Ioc]) (by norm_num [mem_Icc])
  intro u hu
  have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0 : ℝ)))
  have a : Tendsto (fun x => electronB*x) (𝓝[>] (0 : ℝ)) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using t.const_mul electronB, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_nonneg electronB_pos.le (le_of_lt hx)
  have l := (weight_continuous 0 self_mem_Ici).tendsto.comp a
  have j := l.const_mul (electronScale * 0.0007202)
  rw [weight_zero, mul_one] at j
  refine le_of_tendsto j ?_
  filter_upwards [self_mem_nhdsWithin, t.eventually (gt_mem_nhds zero_lt_one)] with x hx h
  exact hu (one_atom ⟨hx,le_of_lt h⟩ (by norm_num [mem_Icc]))

private lemma log_electron :
    log ((1+electronB)/electronB) ∈ Icc (12.58 : ℝ) 12.65 := by
  have h := electronB_pos
  constructor
  · have l : exp 13 ≤ 2.718282 ^ 13 := by
      rw [show exp 13 = exp 1 ^ 13 by simp]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    have t : 1.51 ≤ exp 0.42 := by
      refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [le_log_iff_exp_le (by positivity), show (12.58 : ℝ) = 13-0.42 by norm_num, exp_sub]
    refine le_trans (div_le_div₀ (by norm_num) l (by norm_num) t) ?_
    norm_num [electronB]
  have l : 2.71828 ^ 12 ≤ exp 12 := by
    rw [show exp 12 = exp 1 ^ 12 by simp]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have t : 1.90 ≤ exp 0.65 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [log_le_iff_le_exp (by positivity), show (12.65 : ℝ) = 12+0.65 by norm_num, exp_add]
  refine le_trans ?_ (mul_le_mul l t (by norm_num) (exp_pos _).le)
  norm_num [electronB]

private theorem threshold_weight :
    weight electronB ∈ Icc (0.9998937 : ℝ) 0.9998945 := by
  have h := electronB_pos
  obtain ⟨l,u⟩ := correction_log h
  obtain ⟨a,c⟩ := log_electron
  rw [weight_formula h]
  unfold electronB at *
  constructor <;> linarith

/-- Zero is excluded. A single mass at threshold attains a positive
value below the three-moment lower bound. -/
theorem first_minimum :
    0 ∉ firstResponses ∧ sInf firstResponses ∈ firstResponses ∧
      sInf firstResponses < 1.85517 := by
  have l := first_extremes.1
  have h : 0 < electronScale := by linarith [scale_range.1]
  have a : 0 < weight electronB := by linarith [threshold_weight.1]
  rw [l.csInf_eq]
  refine ⟨fun h₀ => (not_lt_of_ge (l.2 h₀)) (by positivity), l.1, ?_⟩
  have t := mul_le_mul_of_nonneg_left threshold_weight.2
    (by positivity : 0 ≤ electronScale * 0.000715)
  linarith [scale_range.2]

/-- Width of the smallest closed interval containing the one-moment responses.
The electron and pion masses and the recoil coupling are those of HadronTest. -/
theorem first_width :
    sSup firstResponses - sInf firstResponses ∈ Ioo (0.013688 : ℝ) 0.013690 := by
  obtain ⟨l,u⟩ := first_extremes
  rw [l.csInf_eq, u.sSup_eq, mul_assoc, ← mul_sub]
  have k := threshold_weight
  have y : 0 ≤ 0.0007202 - 0.000715 * weight electronB := by linarith [k.2]
  constructor
  · exact lt_of_lt_of_le (by linarith [k.2]) (mul_le_mul_of_nonneg_right scale_range.1 y)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right scale_range.2 y) (by linarith [k.1])

end Zitter.Hadronic
