/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScaleObservables
import Zitter.BallCapacity

/-!
# One absolute length distinguishes dilations of any normalized wave

Use the spatial weight 1 / (1 + k² |x|²), where 1/k is a length
prescribed independently of the wave. A sharp ball could miss a gap
in the support. This smooth weight changes strictly with k away from
the origin. Unit charge suffices even with infinite spatial moments.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {ρ : Space → ℝ} {k r s u : ℝ}

/-- A smooth radial weight in [0,1], at half strength at radius 1/k for k > 0. -/
def radialWeight (k : ℝ) (x : Space) : ℝ := (1 + k^2 * radius3 x ^ 2)⁻¹

/-- A weighted charge, without an assumption on the decay of the tails. -/
def weightedCharge (ρ : Space → ℝ) (k : ℝ) : ℝ := ∫ x, radialWeight k x * ρ x

theorem radialWeight_range (k : ℝ) (x : Space) :
    0 < radialWeight k x ∧ radialWeight k x ≤ 1 := by
  unfold radialWeight
  exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

theorem radialWeight_strict {x : Space} (hx : x ≠ 0) (hr : 0 ≤ r) (h : r < s) :
    radialWeight s x < radialWeight r x := by
  have d := mt (radius3_zero_iff x).mp hx
  apply (inv_lt_inv₀ (by positivity : 0 < 1 + s^2 * radius3 x ^ 2) (by positivity)).mpr
  exact add_lt_add_right (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h hr (by decide))
    (sq_pos_of_ne_zero d)) _

theorem radialWeight_smul (hr : 0 < r) (k : ℝ) (x : Space) :
    radialWeight (k/r) (r • x) = radialWeight k x := by
  have h : radius3 (r • x) ^ 2 = r^2 * radius3 x ^ 2 := by
    simp only [radius3_sq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [radialWeight, radialWeight, h, div_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

theorem weightedCharge_zero (ρ : Space → ℝ) : weightedCharge ρ 0 = ∫ x, ρ x := by
  simp [weightedCharge, radialWeight]

private theorem weight_meas (h : Integrable ρ) (k : ℝ) :
    AEStronglyMeasurable (fun x => radialWeight k x * ρ x) volume := by
  have c : Continuous (fun x => radius3 x ^ 2) := by
    simp only [radius3_sq]
    fun_prop
  have w : Continuous (radialWeight k) :=
    (continuous_const.add (continuous_const.mul c)).inv₀ (fun x =>
      (show 0 < 1 + k^2 * radius3 x ^ 2 by positivity).ne')
  exact w.aestronglyMeasurable.mul h.aestronglyMeasurable

private theorem weight_dom (ρ : Space → ℝ) (k : ℝ) :
    ∀ᵐ x ∂volume, ‖radialWeight k x * ρ x‖ ≤ ‖ρ x‖ := by
  filter_upwards with x
  obtain ⟨p, b⟩ := radialWeight_range k x
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos p]
  exact mul_le_of_le_one_left (norm_nonneg _) b

theorem weightedCharge_integrable (h : Integrable ρ) (k : ℝ) :
    Integrable (fun x => radialWeight k x * ρ x) :=
  h.norm.mono' (weight_meas h k) (weight_dom ρ k)

theorem weightedCharge_continuous (h : Integrable ρ) : Continuous (weightedCharge ρ) := by
  apply continuous_of_dominated (weight_meas h) (weight_dom ρ) h.norm
  filter_upwards with x
  exact (continuous_const.add ((continuous_id.pow 2).mul continuous_const)).inv₀
    (fun k => (show 0 < 1 + k^2 * radius3 x ^ 2 by positivity).ne') |>.mul continuous_const

private theorem off_origin : ∀ᵐ x : Space ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

theorem weightedCharge_limit (h : Integrable ρ) :
    Tendsto (weightedCharge ρ) atTop (𝓝 0) := by
  have z : (∫ _ : Space, (0 : ℝ)) = 0 := by simp
  rw [← z]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖ρ x‖)
    (Eventually.of_forall (weight_meas h)) (Eventually.of_forall (weight_dom ρ)) h.norm
  filter_upwards [off_origin] with x hx
  have pos := sq_pos_of_ne_zero (mt (radius3_zero_iff x).mp hx)
  have t : Tendsto (fun k : ℝ => 1 + k^2 * radius3 x ^ 2) atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℝ => k^2 * radius3 x ^ 2)
      (fun k => le_add_of_nonneg_left one_pos.le)
    exact Tendsto.atTop_mul_const pos (tendsto_pow_atTop (by decide))
  simpa only [Pi.inv_apply, radialWeight, zero_mul] using (t.inv_tendsto_atTop.mul_const (ρ x))

/-- Strictness uses absolute continuity of ρ dx. All of a unit
charge cannot be confined to the one exceptional point at the origin. -/
theorem weightedCharge_strict (hn : ∫ x, ρ x = 1) (hp : ∀ x, 0 ≤ ρ x) :
    StrictAntiOn (weightedCharge ρ) (Ici 0) := by
  have hi := Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)
  intro r hr s _ h
  let f := fun x => radialWeight r x * ρ x - radialWeight s x * ρ x
  have fi : Integrable f := (weightedCharge_integrable hi r).sub (weightedCharge_integrable hi s)
  have fp : 0 ≤ᵐ[volume] f := by
    filter_upwards [off_origin] with x hx
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (radialWeight_strict hx hr h).le (hp x))
  rw [← sub_pos, weightedCharge, weightedCharge, ← integral_sub
    (weightedCharge_integrable hi r) (weightedCharge_integrable hi s)]
  refine lt_of_le_of_ne (integral_nonneg_of_ae fp) (fun e => ?_)
  have ae := (integral_eq_zero_iff_of_nonneg_ae fp fi).mp e.symm
  have z : ρ =ᵐ[volume] 0 := by
    filter_upwards [ae, off_origin] with x eq hx
    change radialWeight r x * ρ x - radialWeight s x * ρ x = 0 at eq
    rw [← sub_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (sub_pos.mpr (radialWeight_strict hx hr h)).ne'
  have c := integral_congr_ae z
  simp [hn] at c


/-- Every fraction strictly between zero and one has exactly one
inverse length. This statement does not require a finite rms radius. -/
theorem weightedCharge_unique (hn : ∫ x, ρ x = 1) (hp : ∀ x, 0 ≤ ρ x)
    (lo : 0 < u) (hi : u < 1) :
    ∃! k : ℝ, 0 < k ∧ weightedCharge ρ k = u := by
  have h := Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)
  obtain ⟨K, hk, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((weightedCharge_limit h).eventually (gt_mem_nhds lo))).exists
  obtain ⟨k, hmem, hu⟩ := intermediate_value_Icc' hk.le
    (weightedCharge_continuous h).continuousOn (show u ∈ Icc (weightedCharge ρ K)
      (weightedCharge ρ 0) from ⟨he.le, by rw [weightedCharge_zero, hn]; exact hi.le⟩)
  have p : 0 < k := hmem.1.lt_of_ne (by
    rintro rfl
    rw [weightedCharge_zero, hn] at hu
    exact hi.ne hu.symm)
  refine ⟨k, ⟨p, hu⟩, fun b hb =>
    (weightedCharge_strict hn hp).injOn hb.1.le p.le (hb.2.trans hu.symm)⟩

/-- The fixed weight on a resized wave is the original wave tested
at inverse length k/r. Both charges are evaluated on the initial slice. -/
theorem dilate_weightedCharge (ψ : Spinor) (hr : 0 < r) (k : ℝ) :
    weightedCharge (fun x => waveCurrent (dilateWave r ψ (slice 0 x)) 0) k =
      weightedCharge (fun x => waveCurrent (ψ (slice 0 x)) 0) (k/r) := by
  have h := (dilate_current_test hr ψ 0 0 (radialWeight (k/r))).2
  simpa only [weightedCharge, radialWeight_smul hr, mul_zero] using h

/-- Fix an external inverse length k and one weighted charge reading.
This selects a unique positive dilation of a given normalized wave,
even if the bare mass and total energy both vanish. It does not
establish uniqueness across unrelated wave shapes. -/
theorem one_ruler_selects_scale (hn : chargeAt ψ 0 = 1) (hk : 0 < k)
    (lo : 0 < u) (hi : u < 1) :
    ∃! r : ℝ, 0 < r ∧
      weightedCharge (fun x => waveCurrent (dilateWave r ψ (slice 0 x)) 0) k = u := by
  have h : (∫ x, waveCurrent (ψ (slice 0 x)) 0) = 1 := (profile_charge ψ 0).trans hn
  obtain ⟨b, ⟨hb, he⟩, unique⟩ := weightedCharge_unique h (fun _ => density_nonneg _) lo hi
  have pos := div_pos hk hb
  refine ⟨k/b, ⟨pos, ?_⟩, ?_⟩
  · rwa [dilate_weightedCharge _ pos, div_div_cancel₀ hk.ne']
  rintro r ⟨hr, ur⟩
  rw [dilate_weightedCharge _ hr] at ur
  have e := unique (k/r) ⟨div_pos hk hr, ur⟩
  rw [← e, div_div_cancel₀ hk.ne']

/-- A matched inverse length always gives the old reading. -/
theorem matched_ruler (ψ : Spinor) (hr : 0 < r) (k : ℝ) :
    weightedCharge (fun x => waveCurrent (dilateWave r ψ (slice 0 x)) 0) (r*k) =
      weightedCharge (fun x => waveCurrent (ψ (slice 0 x)) 0) k := by
  rw [dilate_weightedCharge _ hr, mul_div_cancel_left₀ _ hr.ne']

end Zitter.SelfField
