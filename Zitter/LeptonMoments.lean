/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LeptonPolynomial
import Zitter.LeptonRemainder
import Zitter.ElectronDispersion

/-!
# Exact moments of the lepton-pair spectrum

The substitution z = 1-2v turns the inverse pair mass into v(1-v).
The two logs have identical integrals by reflection. The remaining
polynomial moments are evaluated with rational coefficients.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Real Set MeasureTheory VectorMoment.Poly

@[fun_prop] theorem profile_cont (j : ℕ) : Continuous (profile j) := by
  unfold profile numerator inversePair
  fun_prop

private theorem even (j : ℕ) (z : ℝ) : profile j (-z) = profile j z := by
  simp [profile, numerator, inversePair]

private theorem change_speed (f : ℝ → ℝ) (cf : Continuous f) (ev : ∀ u, f (-u) = f u) :
    (∫ z : ℝ in Ioo 0 1, f z) = ∫ v : ℝ in Ioo 0 1, f (1-2*v) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    fold_even f cf.continuousOn ev]

theorem profile_integrable (j : ℕ) : IntegrableOn (profile j) (Ioo 0 1) :=
  ((profile_cont j).integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self

/-- The three ordinary polynomial moments. -/
theorem profile_areas :
    (∫ z : ℝ in Ioo 0 1, profile 0 z) = 4/5 ∧
    (∫ z : ℝ in Ioo 0 1, profile 1 z) = 3/35 ∧
    (∫ z : ℝ in Ioo 0 1, profile 2 z) = 4/315 := by
  have e (j : ℕ) (p : Coeff) (h : ∀ v, profile j (1-2*v) = value p v) :
      (∫ z : ℝ in Ioo 0 1, profile j z) = (area p 0 : ℝ) := by
    rw [change_speed _ (profile_cont j) (even j)]
    simp_rw [h]
    exact value_integral _
  have a := e 0 [2,-4,-12,32,-16] (by
    intro v; norm_num [profile,numerator,inversePair,value]; ring)
  have b := e 1 [0,2,-6,-8,44,-48,16] (by
    intro v; norm_num [profile,numerator,inversePair,value]; ring)
  have c := e 2 [0,0,2,-8,-2,52,-92,64,-16] (by
    intro v; norm_num [profile,numerator,inversePair,value]; ring)
  rw [a,b,c]
  norm_num [area]

private theorem cont (j : ℕ) :
    Continuous (fun z => profile (j+1) z * (-log (inversePair z))) := by
  have e (z : ℝ) : profile (j+1) z * (-log (inversePair z)) =
      -profile j z * (inversePair z * log (inversePair z)) := by
    unfold profile
    rw [pow_succ]
    ring
  simp_rw [e]
  unfold inversePair
  fun_prop

private theorem log_integrals (j : ℕ) (p : Coeff)
    (h : ∀ v, profile (j + 1) (1 - 2 * v) = v * value p v) :
    (∫ z : ℝ in Ioo 0 1, profile (j+1) z * (-log (inversePair z))) =
      2 * (logArea p 0 : ℝ) := by
  let F (v : ℝ) := v*value p v*(-log v)
  have c : Continuous F := by
    have e (v : ℝ) : F v = -(value p v * (v*log v)) := by unfold F; ring
    simp_rw [show F = fun v => -(value p v * (v*log v)) from funext e]
    fun_prop
  have g : Continuous (fun v => F (1-v)) := by fun_prop
  have e (v : ℝ) (hv : v ∈ Ioo 0 1) :
      profile (j+1) (1-2*v) * (-log (inversePair (1-2*v))) = F v + F (1-v) := by
    have b : profile (j+1) (1-2*v) = (1-v)*value p (1-v) := by
      rw [← h, show 1-2*(1-v) = -(1-2*v) by ring, even]
    unfold F
    rw [← h, ← b, show inversePair (1-2*v) = v*(1-v) by unfold inversePair; ring,
      log_mul hv.1.ne' (sub_pos.mpr hv.2).ne']
    ring
  rw [change_speed _ (cont j) (by intro u; simp [even, inversePair]),
    setIntegral_congr_fun measurableSet_Ioo e, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (c.intervalIntegrable _ _) (g.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  unfold F
  rw [log_integral]
  ring

theorem log_profile_area (j : ℕ) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (logProfile (j + 1) d) (Ioo 0 1) ∧
    (∫ z : ℝ in Ioo 0 1, logProfile (j + 1) d z) =
      (-log d)*(∫ z : ℝ in Ioo 0 1, profile (j+1) z) +
        ∫ z : ℝ in Ioo 0 1, profile (j+1) z * (-log (inversePair z)) := by
  have i := (profile_integrable (j+1)).const_mul (-log d)
  have k := ((cont j).integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := 1))
    |>.mono_set Ioo_subset_Icc_self
  have e : logProfile (j + 1) d =ᵐ[volume.restrict (Ioo 0 1)]
      fun z => (-log d)*profile (j+1) z + profile (j+1) z * (-log (inversePair z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [logProfile, log_mul hd.ne' (inverse_range hz).1.ne']
    ring
  refine ⟨(i.add k).congr e.symm,?_⟩
  rw [integral_congr_ae e, integral_add i k, integral_const_mul]

/-- Log moments used in the correction and its certified remainder. -/
theorem log_profile_values {d : ℝ} (hd : 0 < d) :
    (∫ z : ℝ in Ioo 0 1, logProfile 1 d z) = -log d * (3/35) + 212/1225 ∧
    (∫ z : ℝ in Ioo 0 1, logProfile 2 d z) = -log d * (4/315) + 2299/99225 := by
  have a := log_integrals 0 [2,-6,-8,44,-48,16] (by
    intro v; norm_num [profile, numerator, inversePair, value]; ring)
  have b := log_integrals 1 [0,2,-8,-2,52,-92,64,-16] (by
    intro v; norm_num [profile, numerator, inversePair, value]; ring)
  rw [(log_profile_area 0 hd).2, (log_profile_area 1 hd).2, a,b,
    profile_areas.2.1, profile_areas.2.2]
  norm_num [logArea]

end Zitter.ElectronLoop
