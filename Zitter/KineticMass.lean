/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StrictVariance

/-!
# Reading the mass from a wave in calibrated units

Take the real pairing of βψ with the kinetic time momentum on
a finite interval. The spatial displacement flux integrates to
zero. The data in this measurement are the spinor, its time
derivative and the scalar potential at known coupling. It is
an inverse identity, so it requires a time or energy standard.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}


private abbrev β₀ := CorrelationCircle.B
variable {c d : ℝ}

variable {s E : ℝ}

/-- The time pairing with βψ reads off the mass on any finite
normalized slab. No Maxwell equation or return is required. -/
theorem kinetic_mass_reading (eq : DiracMatrixA m 1 q a ψ)
    (ha : Continuous a) (hψ : ContDiff ℝ 2 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P)) :
    Integrable (fun z => columnPair (β₀.mulVec (profile ψ z))
      (profile (kineticColumn q a ψ 0) z)) (slab P) ∧
    ((∫ z, columnPair (β₀.mulVec (profile ψ z))
      (profile (kineticColumn q a ψ 0) z) ∂slab P) / P) = m := by
  obtain ⟨hi, e⟩ := displacement_cancel ha hψ charge hp hv
  obtain ⟨hc, n⟩ := slab_charge hψ.continuous charge hp
  have w (z) : columnPair (β₀.mulVec (profile ψ z)) (profile (kineticColumn q a ψ 0) z) =
      columnPair (β₀.mulVec (profile ψ z)) (profile (spatialAction q a ψ) z) +
      m * waveCurrent (profile ψ z) 0 := by
    have p : profile (kineticColumn q a ψ 0) z =
        profile (spatialAction q a ψ) z + m • β₀.mulVec (profile ψ z) := by
      simp only [profile, spatialAction_time eq (hψ.differentiable (by decide)), sub_add_cancel]
    rw [p, columnPair_swap, columnPair_add, columnPair_smul, columnPair_self,
      beta_density, columnPair_swap]
  simp_rw [w]
  refine ⟨hi.add (hc.const_mul _), ?_⟩
  rw [integral_add hi (hc.const_mul _), integral_const_mul, e, n, zero_add,
    mul_div_cancel_right₀ _ hp.ne']

/-- Uniqueness for a single dimensionful wave history with its
potential fixed, including the zero-mass case. -/
theorem same_history_same_mass (eq : DiracMatrixA m 1 q a ψ)
    (ha : Continuous a) (hψ : ContDiff ℝ 2 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    {m' : ℝ} (eq' : DiracMatrixA m' 1 q a ψ) : m = m' :=
  (kinetic_mass_reading eq ha hψ charge hp hv).2.symm.trans
    (kinetic_mass_reading eq' ha hψ charge hp hv).2

theorem fieldDensity_continuous (ha : ContDiff ℝ 2 a) : Continuous (fieldDensity a) := by
  have cs : Continuous (fun z : ℝ × Space => slice z.1 z.2) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp only [slice] <;> fun_prop
  have cf (i j) : Continuous (fun z : ℝ × Space => strength a i j (slice z.1 z.2)) :=
    (smooth_strength ha i j).continuous.comp cs
  have h (z) : fieldDensity a z =
      (strength a 1 0 (slice z.1 z.2) ^ 2 + strength a 2 0 (slice z.1 z.2) ^ 2 +
      strength a 3 0 (slice z.1 z.2) ^ 2 + strength a 1 2 (slice z.1 z.2) ^ 2 +
      strength a 2 3 (slice z.1 z.2) ^ 2 + strength a 3 1 (slice z.1 z.2) ^ 2) / 2 := by
    unfold fieldDensity
    linarith only [radiation_energy a (slice z.1 z.2)]
  rw [funext h]
  exact ((((((cf 1 0).pow 2).add ((cf 2 0).pow 2)).add ((cf 3 0).pow 2)).add
    ((cf 1 2).pow 2)).add ((cf 2 3).pow 2) |>.add ((cf 3 1).pow 2)).div_const _

private theorem interior_point {f : ℝ × Space → ℝ}
    (c : Continuous f) (nn : 0 ≤ f) (he : Integrable f (slab P))
    (hp : 0 < P) (e : (∫ z, f z ∂slab P) = 0) (x : Space) :
    f (P/2, x) = 0 := by
  have ae := (integral_eq_zero_iff_of_nonneg nn he).mp e
  have es : slab P = (volume.prod volume).restrict (Ioc 0 P ×ˢ (univ : Set Space)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [es] at ae
  have h : f =ᵐ[(volume.prod volume).restrict (Ioo 0 P ×ˢ (univ : Set Space))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl) ae
  exact Measure.eqOn_open_of_ae_eq h (isOpen_Ioo.prod isOpen_univ) c.continuousOn
    continuous_zero.continuousOn
    (show (P/2,x) ∈ _ from ⟨⟨by positivity, by linarith⟩, mem_univ _⟩)

/-- A finite slab of a normalized charged wave has positive field
energy. The only Maxwell input used here is Gauss's law. -/
theorem positive_field_mean (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (hq : q ≠ 0) (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (he : Integrable (fieldDensity a) (slab P)) :
    0 < ((∫ z, fieldDensity a z ∂slab P) / P) := by
  have c := fieldDensity_continuous ha
  have nn : 0 ≤ fieldDensity a := fun _ => radiation_nonneg _ _
  have hn : (∫ x, waveCurrent (ψ (slice (P/2) x)) 0) = 1 :=
    (profile_charge ψ (P/2)).trans (charge _)
  have bad : (∫ z, fieldDensity a z ∂slab P) ≠ 0 := fun e =>
    src.no_empty_field ha hq (P/2) hn (interior_point c nn he hp e)
  exact div_pos (lt_of_le_of_ne (integral_nonneg nn) bad.symm) hp

end Zitter.SelfField
