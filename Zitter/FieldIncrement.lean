/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.EnergyDefect

/-!
# Field cost on an arbitrary time interval

For arbitrary signed E compare mψ − Eβψ with the full covariant energy column
Hₛψ + mβψ. Their cross term integrates to minus m times the field
energy integral. The exact cancellation on each interval is what
allows the trace and action costs of disjoint intervals to be added.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {E Q : ℝ}

private abbrev β₀ := CorrelationCircle.B

/-- Space-time volume on (Q,P] × ℝ³. -/
abbrev slabBetween (Q P : ℝ) : Measure (ℝ × Space) :=
  (volume.restrict (Ioc Q P)).prod volume

theorem slab_partition (hq : 0 ≤ Q) (le : Q ≤ P) :
    slab P = slab Q + slabBetween Q P := by
  have dis : Disjoint (Ioc 0 Q) (Ioc Q P) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  unfold slab slabBetween
  rw [← Ioc_union_Ioc_eq_Ioc hq le, Measure.restrict_union dis measurableSet_Ioc, Measure.add_prod]

theorem between_le (hq : 0 ≤ Q) (P : ℝ) : slabBetween Q P ≤ slab P :=
  Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_left hq)) le_rfl

theorem integral_between {f : ℝ × Space → ℝ} (hq : 0 ≤ Q) (le : Q ≤ P)
    (hi : Integrable f (slab P)) :
    (∫ z, f z ∂slabBetween Q P) = (∫ z, f z ∂slab P) - ∫ z, f z ∂slab Q := by
  have h := integral_add_measure (hi.mono_measure (slab_le le))
    (hi.mono_measure (between_le hq P))
  rw [← slab_partition hq le] at h
  rw [h, add_sub_cancel_left]

private theorem gap_norm (sat : |E| = m) (u : Col) :
    waveCurrent (m • u + (-E) • β₀.mulVec u) 0 =
      2 * (E^2 * waveCurrent u 0 - E*m * scalarDensity u) := by
  rw [density_shift, current_smul, Pi.smul_apply, smul_eq_mul, columnPair_smul,
    beta_density, columnPair, scalarDensity, show m^2 = E^2 by rw [← sat, sq_abs]]
  unfold β₀
  ring

private theorem energy_norm (m : ℝ) (u v : Col) :
    waveCurrent (v + m • β₀.mulVec u) 0 = waveCurrent v 0 +
      2*m * columnPair (β₀.mulVec u) v + m^2 * waveCurrent u 0 := by
  rw [density_shift, columnPair_swap v, beta_density]

private theorem pairing (m E : ℝ) (u v : Col) :
    columnPair (m • u + (-E) • β₀.mulVec u) (v + m • β₀.mulVec u) =
    m * (m * scalarDensity u + columnPair u v) - m*E * waveCurrent u 0 -
      E * columnPair (β₀.mulVec u) v := by
  rw [columnPair_swap, columnPair_add, columnPair_smul, columnPair_swap v,
    columnPair_swap (β₀.mulVec u), columnPair_add, columnPair_add, columnPair_smul,
    columnPair_smul, columnPair_smul, columnPair_smul, columnPair_self, beta_density]
  change _ = m * (m * columnPair u (β₀.mulVec u) + columnPair u v) - _ - _
  ring

/-- The first column has squared norm 2m times the increase of the
trace gap. Both energy signs give the same formula. -/
theorem gap_column_integral (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hm : 0 < m) (sat : |E| = m) (hq : 0 < Q) (le : Q ≤ P) :
    let u := fun z => m • profile ψ z + (-E) • β₀.mulVec (profile ψ z)
    Integrable (fun z => waveCurrent (u z) 0) (slabBetween Q P) ∧
    (∫ z, waveCurrent (u z) 0 ∂slabBetween Q P) =
      2*m * (traceGap m E ψ P - traceGap m E ψ Q) := by
  have hp := hq.trans_le le
  have hi : Integrable (fun z => E^2 * waveCurrent (profile ψ z) 0 -
      E*m * scalarDensity (profile ψ z)) (slab P) :=
    ((slab_charge hψ charge hp).1.const_mul _).sub ((scalar_integrable hψ charge hp).const_mul _)
  simp only [gap_norm sat]
  refine ⟨(hi.mono_measure (between_le hq.le P)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_between hq.le le hi,
    ← traceGap_integral hψ charge hm sat hp, ← traceGap_integral hψ charge hm sat hq]
  ring


/-- Pointwise energy and spin pairing expressed through total and
electromagnetic energy. This uses the actual matrix equation. -/
private theorem cross_energy (eq : DiracMatrixA m 1 q a ψ) (hψ : Differentiable ℝ ψ)
    (E : ℝ) (z : ℝ × Space) :
    let u := profile ψ z
    let v := profile (spatialAction q a ψ) z
    columnPair (m • u + (-E) • β₀.mulVec u) (v + m • β₀.mulVec u) =
      m * (totalStress q a ψ 0 0 z.1 z.2 - fieldDensity a z) - m*E * waveCurrent u 0 -
      E * columnPair (β₀.mulVec u) v := by
  dsimp only
  rw [pairing, totalStress, fieldDensity, add_sub_cancel_right, matter_energy_split eq hψ]
  rfl

/-- Arbitrary signed energy. The squared field integral uses only the
increase of the squared column discrepancy over the same interval.
No return, moment hypothesis or absolute energy threshold is required. -/
theorem field_defect_increment (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hq : 0 < Q) (le : Q ≤ P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) :
    Integrable (fieldDensity a) (slabBetween Q P) ∧
    m^2 * (∫ z, fieldDensity a z ∂slabBetween Q P)^2 ≤
      (energyDefect m E ψ P - energyDefect m E ψ Q) *
        (m^2*(P-Q) + ∫ z, actionDensity q a ψ z ∂slabBetween Q P) := by
  have hp := hq.trans_le le
  let I := slabBetween Q P
  have sub : I ≤ slab P := between_le hq.le P
  let u := profile ψ
  let v := profile (spatialAction q a ψ)
  let d := fun z => columnPair (β₀.mulVec (u z)) (v z)
  let T := fun z : ℝ × Space => totalStress q a ψ 0 0 z.1 z.2
  have ht : Integrable T (slab P) := (hd 0 0).bulk P hp.le
  have hc := coupled_conserved eq src ha hψ fun i j => (hd i j).smooth
  have tot : (∫ z, T z ∂I) = (P-Q)*E := by
    rw [integral_between hq.le le ht, slab_constant hp.le ht (fun _ => decaying_energy hd hc),
      slab_constant hq.le (ht.mono_measure (slab_le le)) (fun _ => decaying_energy hd hc),
      energy, sub_mul]
  obtain ⟨hu, n⟩ := slab_charge hψ.continuous charge hp
  have N : (∫ z, waveCurrent (u z) 0 ∂I) = P-Q := by
    rw [integral_between hq.le le hu, n, (slab_charge hψ.continuous charge hq).2]
  obtain ⟨hj, zero⟩ := displacement_cancel ha.continuous hψ charge hp hv
  have D : (∫ z, d z ∂I) = 0 := by
    rw [integral_between hq.le le hj, zero, (displacement_cancel ha.continuous hψ charge hq
      (hv.mono_measure (slab_le le))).2, sub_self]
  have hf := (field_variance eq src ha hψ charge hd hp hv rfl energy).1.mono_measure sub
  let g (z) := m • u z + (-E) • β₀.mulVec (u z)
  let w (z) := v z + m • β₀.mulVec (u z)
  have hi : Integrable (fun z => actionDensity q a ψ z + 2*m * d z) I :=
    (hv.mono_measure sub).add ((hj.mono_measure sub).const_mul (2*m))
  have hi' := (hu.mono_measure sub).const_mul (m^2)
  have hw : Integrable (fun z => waveCurrent (w z) 0) I := by
    simp only [w, energy_norm]
    exact hi.add hi'
  have W : (∫ z, waveCurrent (w z) 0 ∂I) =
      m^2*(P-Q) + ∫ z, actionDensity q a ψ z ∂I := by
    simp only [w, energy_norm]
    change (∫ z, actionDensity q a ψ z + 2*m * d z + m^2 * waveCurrent (u z) 0 ∂I) = _
    have id : Integrable d I := hj.mono_measure sub
    rw [integral_add hi hi', integral_add (hv.mono_measure sub)
      (id.const_mul _), integral_const_mul, integral_const_mul, D, N,
      mul_zero, add_zero, add_comm]
  have hi₁ : Integrable (fun z => m * (T z - fieldDensity a z)) I :=
    ((ht.mono_measure sub).sub hf).const_mul m
  have hi₂ := (hu.mono_measure sub).const_mul (m*E)
  have hi₃ : Integrable (fun z => E * d z) I := (hj.mono_measure sub).const_mul E
  have hi₄ : Integrable (fun z => m * (T z - fieldDensity a z) - m*E * waveCurrent (u z) 0) I :=
    hi₁.sub hi₂
  have H : (fun z => columnPair (g z) (w z)) = fun z =>
      m * (T z - fieldDensity a z) - m*E * waveCurrent (u z) 0 - E * d z :=
    funext (cross_energy eq (hψ.differentiable (by decide)) E)
  have ig : Integrable (fun z => columnPair (g z) (w z)) I :=
    H.symm ▸ (hi₄.sub hi₃)
  have G : (∫ z, columnPair (g z) (w z) ∂I) = -m * ∫ z, fieldDensity a z ∂I := by
    rw [H, integral_sub hi₄ hi₃, integral_sub hi₁ hi₂, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_sub (ht.mono_measure sub) hf, tot, N, D]
    ring
  obtain ⟨ig', gap⟩ := energyDefect_column hψ.continuous charge hp m E
  have j := integral_columnPair (u := g) (v := w) (ig'.mono_measure sub) hw ig
  rw [G, W] at j
  have diff : (∫ z, waveCurrent (g z) 0 ∂I) = energyDefect m E ψ P - energyDefect m E ψ Q := by
    rw [integral_between hq.le le ig', gap, (energyDefect_column hψ.continuous charge hq m E).2]
  rw [diff, mul_pow, neg_sq] at j
  exact ⟨hf, j⟩

/-- At absolute energy m, on any interval (Q,P], the squared
field integral is controlled by the trace gap acquired DURING that
interval and its own integrated action. The action need only be
integrable up to P. A bound on its long-time growth is unnecessary. -/
theorem field_increment (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j)) (hq : 0 < Q) (le : Q ≤ P)
    (hv : Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (sat : |E| = m) :
    Integrable (fieldDensity a) (slabBetween Q P) ∧
    m * (∫ z, fieldDensity a z ∂slabBetween Q P)^2 ≤
      2 * (traceGap m E ψ P - traceGap m E ψ Q) *
        (m^2*(P-Q) + ∫ z, actionDensity q a ψ z ∂slabBetween Q P) := by
  obtain ⟨hi, w⟩ := field_defect_increment eq src ha hψ charge hd hq le hv energy
  obtain ⟨_, gap⟩ := gap_column_integral hψ.continuous charge hm sat hq le
  obtain ⟨ig', e⟩ := energyDefect_column hψ.continuous charge (hq.trans_le le) m E
  rw [integral_between hq.le le ig', e,
    (energyDefect_column hψ.continuous charge hq m E).2] at gap
  rw [gap] at w
  refine ⟨hi, (mul_le_mul_iff_right₀ hm).mp ?_⟩
  linarith only [w]

end Zitter.SelfField
