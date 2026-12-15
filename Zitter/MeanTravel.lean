/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SliceUncertainty

/-!
# Mean travel up to the observation time

Exchange the order of the two time integrals. A current at time s
affects subsequent readings for duration P−s, giving a factor 1/√3
after Cauchy–Schwarz. Only the squared speed of the actual current
enters, with zero cost at the nodes.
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

private theorem average_prefix {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Ioc 0 P))) :
    Integrable (fun t => ∫ s in Ioc 0 t, g s) (volume.restrict (Ioc 0 P)) ∧
    (∫ t in Ioc 0 P, ∫ s in Ioc 0 t, g s) = ∫ s in Ioc 0 P, (P-s)*g s := by
  let μ := volume.restrict (Ioc 0 P)
  let h (t s) := (Iic t).indicator g s
  have eq : Function.uncurry h = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => g p.2) := by
    ext p
    simp [Function.uncurry, h, Set.indicator]
  have i : Integrable (Function.uncurry h) (μ.prod μ) := by
    rw [eq]
    exact (hg.comp_snd μ).indicator (measurableSet_le measurable_snd measurable_fst)
  have l : (fun t => ∫ s, h t s ∂μ) =ᵐ[μ] fun t => ∫ s in Ioc 0 t, g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold h μ
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioc_inter_Iic, inf_eq_right.mpr ht.2]
  refine ⟨i.integral_prod_left.congr l, (integral_congr_ae l).symm.trans ?_⟩
  rw [integral_integral_swap i]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have r : (fun t => h t s) = (Ici s).indicator (fun _ => g s) := by
    ext t
    simp [h, Set.indicator]
  have e : Ici s ∩ Ioc 0 P = Icc s P :=
    Set.ext fun x => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs.1.trans_le h.1, h.2⟩⟩
  unfold μ
  rw [r, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, e,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
    intervalIntegral.integral_const, smul_eq_mul]

private theorem current_speed (u : Col) : ‖current3 u‖^2 = waveCurrent u 0 * speedDensity u := by
  rcases (density_nonneg u).eq_or_lt with z | p
  · have e := (norm_nonneg _).antisymm ((causal_current u).trans_eq z.symm)
    rw [← z, ← e, zero_mul, sq, mul_zero]
  rw [current3_sq, speedDensity, mul_div_cancel₀ _ p.ne']

private theorem time_square (P : ℝ) (hp : 0 < P) :
    (∫ s in Ioc 0 P, (P-s)^2) = P^3/3 := by
  have h (s : ℝ) : HasDerivAt (fun t => -((P-t)^3)/3) ((P-s)^2) s := by
    convert ((((hasDerivAt_id' s).const_sub P).pow 3).neg.div_const 3) using 1
    ring
  rw [← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
      ((by fun_prop : Continuous fun s => (P-s)^2).intervalIntegrable _ _)]
  ring


/-- The time integral of total travel is bounded by the integrated
squared speed with the second moment P³/3 of the remaining time. -/
theorem mean_travel (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P) :
    Integrable (travel ψ) (volume.restrict (Ioc 0 P)) ∧
    (∫ t in Ioc 0 P, travel ψ t)^2 ≤ P^3/3 * ∫ z, speedDensity (profile ψ z) ∂slab P := by
  let g (z) := ‖current3 (profile ψ z)‖
  let ρ (z) := waveCurrent (profile ψ z) 0
  have hm : ∀ᵐ z ∂slab P, z.1 ∈ Ioc 0 P :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have bound (z : ℝ × Space) (hz : z.1 ∈ Ioc 0 P) : ‖P-z.1‖ ≤ P := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hz.2)]
    exact sub_le_self _ hz.1.le
  have c : Continuous (fun z : ℝ × Space => P-z.1) := continuous_const.sub continuous_fst
  have ig : Integrable g (slab P) := current_norm_integrable hψ charge hp
  have ir : Integrable ρ (slab P) := (slab_charge hψ charge hp).1
  have iw : Integrable (fun z => (P-z.1)*g z) (slab P) :=
    ig.bdd_mul c.aestronglyMeasurable (c := P) (hm.mono bound)
  have iu : Integrable (fun z => (P-z.1)^2 * ρ z) (slab P) := by
    apply ir.bdd_mul (c.pow 2).aestronglyMeasurable (c := P^2)
    filter_upwards [hm] with z hz
    rw [Pi.pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound z hz) _
  have n (t : ℝ) : (∫ x, ρ (t, x)) = 1 := (profile_charge ψ t).trans (charge t)
  have a : (∫ z, (P-z.1)^2 * ρ z ∂slab P) = P^3/3 := by
    rw [integral_prod _ iu]
    simp only [integral_const_mul, n, mul_one, time_square P hp]
  have h := integral_sq_of_pointwise iu (speed_integrable hψ charge hp) iw
    (fun _ => mul_nonneg (sq_nonneg _) (density_nonneg _)) (fun _ => (speed_range _).1) (by
      intro z
      dsimp only [g, ρ]
      rw [mul_pow, current_speed, mul_assoc])
  rw [a, integral_prod _ iw] at h
  simp only [integral_const_mul] at h
  obtain ⟨i, e⟩ := average_prefix ig.integral_prod_left
  have j : travel ψ =ᵐ[volume.restrict (Ioc 0 P)] fun t => ∫ s in Ioc 0 t, ∫ x, g (s, x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact integral_prod _ (ig.mono_measure (slab_le ht.2))
  refine ⟨i.congr j.symm, ?_⟩
  rw [integral_congr_ae j, e]
  exact h

/-- A form convenient for comparing a single initial reading with
a time average. u bounds the charge-weighted rms speed on the slab. -/
theorem travel_budget (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) {u : ℝ} (hu : 0 ≤ u)
    (speed : (∫ z, speedDensity (profile ψ z) ∂slab P) ≤ P * u ^ 2) :
    (∫ t in Ioc 0 P, travel ψ t) ≤ P^2 * u / √3 := by
  have h := (mean_travel hψ charge hp).2.trans (mul_le_mul_of_nonneg_left speed (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  linarith only [h]

end Zitter.SelfField
