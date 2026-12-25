/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiPair

/-!
# A Fermi tail has finite moments and never ends
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r : ℝ}

theorem fermi_moments (hz : 0 < z) (ha : 0 < a) (c : ℝ) (k : ℕ) :
    Integrable (fun R : ℝ≥0 => (R : ℝ) ^ k) (fermiSource z a c) := by
  let u := fermiScale z a c
  have p : 0 < u := fermi_scale_pos hz ha c
  have j := (fermi_cont p a c).measurable
  rw [fermiSource, ite_eq_left ⟨hz, ha⟩, shellMeasure,
    integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable,
    integrable_withDensity_iff (j.ennreal_ofReal) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have w := power_int (s := ((k + 2 : ℕ) : ℝ))
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity)) (one_div_pos.mpr ha)
  refine (w.integrable.const_mul (exp (c / a) / u)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have t := mem_Ioi.mp hr
  have g := fermi_pos p a c t
  change ‖(r.toNNReal : ℝ) ^ k * (ENNReal.ofReal (fermiRadial u a c r)).toReal‖ ≤
    exp (c / a) / u * (r ^ ((k + 2 : ℕ) : ℝ) * exp (-(1 / a) * r))
  rw [Real.coe_toNNReal _ t.le, ENNReal.toReal_ofReal g.le,
    Real.norm_of_nonneg (by positivity), Real.rpow_natCast, pow_add]
  exact (mul_le_mul_of_nonneg_left (fermi_envelope p a c r)
    (pow_nonneg t.le k)).trans_eq (by ring)

theorem fermi_tail (hz : 0 < z) (ha : 0 < a) (c : ℝ) (R : ℝ≥0) :
    0 < (fermiSource z a c).real (Ioi R) := by
  have p := fermi_scale_pos hz ha c
  have i := fermi_int p ha c
  have j := i.mono_set (Ioi_subset_Ioi R.coe_nonneg)
  have q : 0 < ∫ r in Ioi (R : ℝ), fermiRadial (fermiScale z a c) a c r := by
    apply (integral_pos_iff_support_of_nonneg_ae _ j).mpr
    · have v := lt_add_one (R : ℝ)
      rw [Measure.restrict_apply' measurableSet_Ioi]
      exact Measure.measure_pos_of_mem_nhds volume (x := (R : ℝ) + 1)
        (inter_mem ((fermi_cont p a c).continuousAt.eventually_ne
          (fermi_pos p a c (R.coe_nonneg.trans_lt v)).ne') (lt_mem_nhds v))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using
      (fermi_pos p a c (R.coe_nonneg.trans_lt hr)).le
  have e := fermi_norm hz ha c
  rw [← Ioc_union_Ioi_eq_Ioi R.coe_nonneg, setIntegral_union
    (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (i.mono_set Ioc_subset_Ioi_self) j] at e
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, fermi_total hz ha c, fermiSource,
    ite_eq_left ⟨hz, ha⟩, shell_enclosed i (fun _ hr => (fermi_pos p a c hr).le)]
  linarith only [e, q]

theorem fermi_no_core (hz : 0 < z) (ha : 0 < a) (c : ℝ) :
    fermiSource z a c {0} = 0 := by
  have p := fermi_scale_pos hz ha c
  rw [← measureReal_eq_zero_iff, show ({0} : Set ℝ≥0) = Iic 0 by ext; simp,
    fermiSource, ite_eq_left ⟨hz, ha⟩, shell_enclosed (fermi_int p ha c)
      (fun _ hr => (fermi_pos p a c hr).le), NNReal.coe_zero, Ioc_self, setIntegral_empty]

theorem fermi_not_ball (hz : 0 < z) (ha : 0 < a) (c : ℝ) (hr : 0 < r) :
    fermiSource z a c ≠ filled z r := by
  intro h
  have v := fermi_tail hz ha c r.toNNReal
  have u : filled z r (Ioi r.toNNReal) = 0 := by
    rw [← compl_Iic]
    exact ae_iff.mp (filled_support hz.le hr)
  rw [h, measureReal_def, u, ENNReal.toReal_zero] at v
  exact lt_irrefl _ v

/-- At fixed second moment, increasing diffuseness strictly lowers both
Dirac readings. -/
theorem fermi_fixed_radius {B : ℝ} (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (hb : 0 < b) (i : b < a)
    (h : nuclearSecond (fermiSource z a c) ≤ nuclearSecond (fermiSource z b d)) :
    (orbital (fermiSource z a c) m).E < (orbital (fermiSource z b d) m).E ∧
      magneticG (fermiSource z a c) B m < magneticG (fermiSource z b d) B m := by
  have ha := hb.trans i
  have u := fermi_total hz ha c
  have v := fermi_total hz hb d
  have k := (fermi_crosses hz hb i.le c d).readings hm hB (by rwa [u]) (by rwa [u])
    (v.trans u.symm) (fermi_moments hz ha c 2) (fermi_moments hz hb d 2) h
  have e : fermiSource z a c ≠ fermiSource z b d :=
    fun t => i.ne ((fermi_unique hz ha hb).mp t).1.symm
  exact ⟨k.1.lt_of_ne (k.2.1.not.mpr e), k.2.2.1.lt_of_ne (k.2.2.2.not.mpr e)⟩

end Zitter.BoundElectron
