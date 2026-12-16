/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ActionCutoff

/-!
# Uncertainty at a fixed scale, with no support assumptions

Pass to the original wave in the compact inequality using only unit
charge, finite spatial Dirac action and finite field energy on the
slice. The cutoff error is controlled before taking the limit.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

open Real
variable {t k : ℝ}

theorem action_limit (ha : Continuous a) (hψ : ContDiff ℝ 2 ψ)
    (charge : chargeAt ψ t = 1) (hv : Integrable (fun x => actionDensity q a ψ (t, x)))
    {f : ℕ → Spacetime → ℝ} {C : ℝ}
    (hf : ∀ n, ContDiff ℝ 2 (f n)) (hf' : ∀ n z, f n z ∈ Icc (0 : ℝ) 1)
    (hg : ∀ n z, (∑ i : Fin 3, firstD (f n) i.succ z ^ 2) ≤ C)
    (lim : ∀ z, ∀ᶠ n in atTop, f n =ᶠ[𝓝 z] 1) :
    Tendsto (fun n => ∫ x, actionDensity q a (fun y => f n y • ψ y) (t, x)) atTop
      (𝓝 (∫ x, actionDensity q a ψ (t, x))) := by
  have i := Integrable.of_integral_ne_zero
    (((profile_charge ψ t).trans charge).trans_ne one_ne_zero)
  apply tendsto_integral_of_dominated_convergence
    (fun x => 2 * actionDensity q a ψ (t, x) + 2*C * waveCurrent (profile ψ (t, x)) 0)
  · intro n
    exact ((current_continuous 0).comp ((action_continuous ha ((hf n).smul hψ) q).comp
      (smooth_slice t).continuous)).aestronglyMeasurable
  · exact (hv.const_mul 2).add (i.const_mul (2*C))
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ actionDensity q a (fun y => f n y • ψ y) (t, x)
      from density_nonneg _)]
    refine (action_cutoff ((hf n).of_le (by decide)) (hψ.of_le (by decide)) q a (t, x)
      (hf' n _)).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hg n _) (by norm_num)) (density_nonneg _)) _
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  filter_upwards [lim (slice t x)] with n hn
  have e : (fun y => f n y • ψ y) =ᶠ[𝓝 (slice t x)] ψ := by
    filter_upwards [hn] with y hy
    simp [hy]
  unfold actionDensity profile spatialAction kineticColumn firstD
  simp only [e.fderiv_eq (𝕜 := ℝ), hn.eq_of_nhds, Pi.one_apply, one_smul]

theorem charge_cut (charge : chargeAt ψ t = 1)
    {f : Spacetime → ℝ} (hf : Continuous f) (range : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    chargeAt (fun y => f y • ψ y) t ≤ 1 := by
  have hn := (profile_charge ψ t).trans charge
  have hi := Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)
  have c := (hf.comp (smooth_slice t).continuous).pow 2
  have h (x) : f (slice t x)^2 ≤ 1 := pow_le_one₀ (range _).1 (range _).2
  rw [← profile_charge]
  simp only [profile, current_smul, Pi.smul_apply, smul_eq_mul]
  apply le_trans _ hn.le
  apply integral_mono (hi.bdd_mul c.aestronglyMeasurable (c := 1)
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (h x))) hi
  exact fun x => mul_le_of_le_one_left (density_nonneg _) (h x)

theorem reading_limit (charge : chargeAt ψ t = 1)
    {f : ℕ → Spacetime → ℝ} (hf : ∀ n, ContDiff ℝ 2 (f n))
    (hf' : ∀ n z, f n z ∈ Icc (0 : ℝ) 1)
    (lim : ∀ z, ∀ᶠ n in atTop, f n =ᶠ[𝓝 z] 1) (k : ℝ) :
    Tendsto (fun n => rulerReading (fun y => f n y • ψ y) t k) atTop
      (𝓝 (rulerReading ψ t k)) := by
  have i := Integrable.of_integral_ne_zero
    (((profile_charge ψ t).trans charge).trans_ne one_ne_zero)
  have w := weightedCharge_integrable i k
  let g (x) := radialWeight k x * waveCurrent (profile ψ (t,x)) 0
  have f1 (n) (x) : ‖f n (slice t x) ^ 2‖ ≤ 1 :=
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (pow_le_one₀ (hf' _ _).1 (hf' _ _).2)
  have h (n) : rulerReading (fun y => f n y • ψ y) t k =
      ∫ x, f n (slice t x) ^ 2 * g x := by
    simp only [rulerReading, weightedCharge, g, profile, current_smul, Pi.smul_apply,
      smul_eq_mul, mul_left_comm (radialWeight k _)]
  simp_rw [h]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
  · intro n
    have c := ((hf n).continuous.comp (smooth_slice t).continuous).pow 2
    exact c.aestronglyMeasurable.mul w.aestronglyMeasurable
  · exact w.norm
  · intro n
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (f1 n x)
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  filter_upwards [lim (slice t x)] with n hn
  simp [hn.eq_of_nhds, g]


/-- A concentration bound on a single time slice. The minimal
coupling, real connection and field energy enter through the
definitions. Neither the Dirac nor the Maxwell equation is needed.
Only charge, action and field energy on this slice must be finite. -/
theorem slice_uncertainty (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (charge : chargeAt ψ t = 1) (hv : Integrable (fun x => actionDensity q a ψ (t, x)))
    (he : Integrable (fun x => fieldDensity a (t, x))) (hk : 0 < k) :
    let U := rulerReading ψ t k
    k * (U + 2*U^2) ≤ √(32/27) * √(∫ x, actionDensity q a ψ (t, x)) +
      √(256/27)*q^2 * ∫ x, fieldDensity a (t, x) := by
  obtain ⟨f, C, _, hf, hr, cp, hg, lim⟩ := spacetime_cutoffs
  have cost (n : ℕ) := compact_uncertainty ha ((hf n).smul hψ)
    (HasCompactSupport.smul_right (f' := fun x => ψ (slice t x)) (cp n t))
    (charge_cut charge (hf n).continuous (hr n)) he hk q
  have w := reading_limit charge hf hr lim k
  have v := action_limit ha.continuous hψ charge hv hf hr hg lim
  exact le_of_tendsto_of_tendsto'
    ((w.add ((w.pow 2).const_mul 2)).const_mul k)
    (((v.sqrt).const_mul _).add_const _) cost

end Zitter.SelfField
