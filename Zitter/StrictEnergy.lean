/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RecurrentSpeed

/-!
# Strict energy bound at nonzero charge

At either endpoint of the scalar interval the wave lies entirely in
one eigenspace of β. The spatial Dirac stress then vanishes. Gauss's
law prevents the remaining field energy from vanishing on that slice.
-/

noncomputable section
namespace Zitter.SelfField
open CorrelationCircle MeasureTheory Set Filter

private abbrev Spinor := Spacetime → Fin 4 → ℂ
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {m q b P E : ℝ}

/-- Saturation of either signed scalar bound on a time slab implies
saturation at every spatial point in the interior. -/
theorem scalar_saturation (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) (hb : b = 1 ∨ b = -1)
    (he : (∫ z, scalarDensity (profile ψ z) ∂slab P) = P * b)
    {t : ℝ} (ht : t ∈ Ioo 0 P) (x : Space) :
    scalarDensity (ψ (slice t x)) = b * waveCurrent (ψ (slice t x)) 0 := by
  let f (z : ℝ × Space) := waveCurrent (profile ψ z) 0 - b * scalarDensity (profile ψ z)
  have hc : Continuous f := ((current_continuous 0).comp (profile_continuous hψ)).sub
    (continuous_const.mul (scalar_continuous.comp (profile_continuous hψ)))
  have hf : 0 ≤ f := by
    intro z
    change 0 ≤ _ - _
    have k := abs_le.mp (scalar_le_density (profile ψ z))
    rcases hb with rfl | rfl <;> linarith
  obtain ⟨hn, n⟩ := slab_charge hψ charge hp
  have hs := (scalar_integrable hψ charge hp).const_mul b
  have hi : Integrable f (slab P) := hn.sub hs
  have zero : (∫ z, f z ∂slab P) = 0 := by
    unfold f
    rw [integral_sub hn hs, integral_const_mul, he, n]
    rcases hb with rfl | rfl <;> ring
  have e := (integral_eq_zero_iff_of_nonneg hf hi).mp zero
  have es : slab P = (volume.prod volume).restrict (Ioc 0 P ×ˢ (univ : Set Space)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [es] at e
  have h : f =ᵐ[(volume.prod volume).restrict (Ioo 0 P ×ˢ (univ : Set Space))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl) e
  have z := Measure.eqOn_open_of_ae_eq h (isOpen_Ioo.prod isOpen_univ) hc.continuousOn
    continuous_zero.continuousOn (show (t, x) ∈ _ from ⟨ht, mem_univ _⟩)
  change waveCurrent (ψ (slice t x)) 0 - b * scalarDensity (ψ (slice t x)) = 0 at z
  rcases hb with rfl | rfl <;> linarith

private theorem pure_energy (eq : DiracMatrixA m 1 q a ψ) (diff : Differentiable ℝ ψ)
    (t : ℝ) (hb : b = 1 ∨ b = -1)
    (sat : ∀ x, scalarDensity (ψ (slice t x)) = b * waveCurrent (ψ (slice t x)) 0)
    (x : Space) : matterStress q a ψ 0 0 (slice t x) = m*b*waveCurrent (ψ (slice t x)) 0 := by
  have w := matter_trace eq diff (slice t x)
  rw [sat, Fin.sum_univ_succ] at w
  simp only [pure_spatial_stress diff q a t b hb sat, mul_zero, Finset.sum_const_zero,
    add_zero, show η 0 = 1 from rfl, one_mul] at w
  exact w.trans (mul_assoc m b _).symm

private theorem continuous_gap {f r : Space → ℝ} {c : ℝ}
    (cf : Continuous f) (cr : Continuous r) (hi : Integrable f)
    (norm : (∫ x, r x) = 1) (energy : (∫ x, f x) = c)
    (pos : ∀ x, 0 ≤ f x - c * r x) (x : Space) : f x - c * r x = 0 := by
  have hr : Integrable r := Integrable.of_integral_ne_zero (norm.trans_ne one_ne_zero)
  have zero : (∫ x, f x - c*r x) = 0 := by
    rw [integral_sub hi (hr.const_mul _), integral_const_mul, norm, mul_one, energy, sub_self]
  have h : Integrable (fun x => f x - c * r x) := hi.sub (hr.const_mul _)
  have vanish := (integral_eq_zero_iff_of_nonneg (fun x => pos x) h).mp zero
  have hcont : Continuous (fun x => f x - c * r x) := cf.sub (continuous_const.mul cr)
  exact congrFun (Measure.eq_of_ae_eq vanish hcont continuous_zero) x

private theorem slice_continuous {F : ℝ → Space → ℝ} (hd : Decaying F)
    (t : ℝ) : Continuous (F t) :=
  (hd.smooth.comp (contDiff_prodMk_right t)).continuous

private theorem extreme_slice (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (t : ℝ) (n : chargeAt ψ t = 1)
    (hb : b = 1 ∨ b = -1)
    (sat : ∀ x, scalarDensity (ψ (slice t x)) = b * waveCurrent (ψ (slice t x)) 0)
    (energy : (∫ x, totalStress q a ψ 0 0 t x) = m * b) : False := by
  let f (x) := totalStress q a ψ 0 0 t x
  let r (x) := waveCurrent (ψ (slice t x)) 0
  have norm : (∫ x, r x) = 1 := (profile_charge ψ t).trans n
  have diff := hψ.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have e (x) : f x - m*b*r x = radiationStress a 0 0 (slice t x) := by
    unfold f r
    rw [totalStress, pure_energy eq diff t hb sat, add_sub_cancel_left]
  have pos (x) : 0 ≤ f x - m*b*r x := by rw [e]; exact radiation_nonneg _ _
  have cf : Continuous f := slice_continuous (hd 0 0) t
  have cr : Continuous r := (current_continuous 0).comp
    (hψ.continuous.comp (differentiable_slice t).continuous)
  have v := continuous_gap (f := f) (r := r) (c := m * b)
    cf cr ((hd 0 0).space t) norm energy pos
  exact src.no_empty_field ha hq t norm fun x => (e x).symm.trans (v x)

/-- Any charged normalized recurrent state of positive bare mass
has strictly smaller absolute energy. No weak-coupling assumption. -/
theorem recurrent_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (hm : 0 < m) (hq : q ≠ 0) (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hp : 0 < P)
    (ret : ∀ (k : Fin 3) x, totalStress q a ψ 0 k.succ P x = totalStress q a ψ 0 k.succ 0 x)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) : |E| < m := by
  have bound := recurrent_speed eq src ha hψ charge hd hp ret energy
  have speed : 0 ≤ ∫ z, speedDensity (profile ψ z) ∂slab P :=
    integral_nonneg fun z => (speed_range _).1
  have e : E^2 ≤ m^2 := (le_add_of_nonneg_right (by positivity)).trans bound
  have ne (c : ℝ) (hc : c = 1 ∨ c = -1) (he : E = m * c) : False := by
    have h := recurrent_energy eq src ha hψ hd hp ret
    rw [energy, he, mul_left_comm] at h
    have sat := scalar_saturation hψ.continuous charge hp hc
      (mul_left_cancel₀ hm.ne' h.symm) (t := P/2) ⟨by positivity, by linarith⟩
    apply extreme_slice eq src ha hψ hq hd (P/2) (charge _) hc sat
    rw [decaying_energy hd (coupled_conserved eq src ha hψ fun i j => (hd i j).smooth)
      (by positivity : 0 ≤ P/2), energy, he]
  have u := (sq_le_sq₀ (abs_nonneg E) hm.le).mp (by rwa [sq_abs])
  rcases u.eq_or_lt with h | h
  · rcases (abs_eq hm.le).mp h with r | r
    · exact (ne 1 (Or.inl rfl) (by linarith)).elim
    · exact (ne (-1) (Or.inr rfl) (by linarith)).elim
  · exact h

end Zitter.SelfField
