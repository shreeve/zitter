/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AlignedSlice
import Zitter.AxialTransport

/-!
# Strict spin projection on a time interval

No return or spatial moment assumption. First integrate the absolute
projection, so that cancellation of opposite signs cannot explain
the strict inequality.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ : Spinor} {a : Pot} {q m t P : ℝ}

private theorem local_equality {f g : Spacetime → ℝ} (cf : Continuous f) (cg : Continuous g)
    (he : (fun z => f (slice z.1 z.2)) =ᵐ[slab P] (fun z => g (slice z.1 z.2)))
    (ht : t ∈ Ioo 0 P) (x : Space) : ∀ᶠ y in 𝓝 (slice t x), f y = g y := by
  have eq : slab P = (volume.prod volume).restrict (Ioo 0 P ×ˢ (univ : Set Space)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [eq] at he
  have cs : Continuous (fun z : ℝ × Space => slice z.1 z.2) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp only [slice] <;> fun_prop
  have h := Measure.eqOn_open_of_ae_eq he (isOpen_Ioo.prod isOpen_univ)
    (cf.comp cs).continuousOn (cg.comp cs).continuousOn
  have e : ∀ᶠ y in 𝓝 (slice t x), y 0 ∈ Ioo 0 P :=
    (continuous_apply 0).continuousAt (isOpen_Ioo.mem_nhds ht)
  filter_upwards [e] with y hy
  have z : slice (y 0) (fun i => y i.succ) = y := by funext i; fin_cases i <;> rfl
  have w := h (show (y 0, fun i : Fin 3 => y i.succ) ∈ _ from ⟨hy, mem_univ _⟩)
  change f (slice (y 0) (fun i => y i.succ)) = g (slice (y 0) (fun i => y i.succ)) at w
  rwa [z] at w

/-- The integrated absolute z spin projection is strictly below the
integrated density on every finite movie of positive total number
for a C² massive charged Maxwell--Dirac wave. No stationarity, decay,
normalization or recurrence hypothesis is used. -/
theorem movie_spin_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hm : m ≠ 0) (hq : q ≠ 0)
    (hn : 0 < ∫ z, waveCurrent (profile ψ z) 0 ∂slab P) :
    (∫ z, |axialCurrent (profile ψ z) 3| ∂slab P) <
      ∫ z, waveCurrent (profile ψ z) 0 ∂slab P := by
  have hi := Integrable.of_integral_ne_zero hn.ne'
  have hj := (axial_bulk hψ.continuous hi 3).abs
  have le (z) : |axialCurrent (profile ψ z) 3| ≤ waveCurrent (profile ψ z) 0 :=
    axial_le_density _ _
  refine (integral_mono hj hi le).lt_of_ne ?_
  intro he
  have ae := (integral_eq_zero_iff_of_nonneg (fun z => sub_nonneg.mpr (le z))
    (hi.sub hj)).mp (by rw [integral_sub hi hj, he, sub_self])
  have w : (fun z => |axialCurrent (profile ψ z) 3|) =ᵐ[slab P]
      (fun z => waveCurrent (profile ψ z) 0) :=
    ae.mono fun _ h => (sub_eq_zero.mp h).symm
  have e {t : ℝ} := local_equality (t := t) (f := fun y => |axialCurrent (ψ y) 3|)
    (g := fun y => waveCurrent (ψ y) 0) ((smooth_axial 1 3).continuous.comp hψ.continuous).abs
    ((current_continuous 0).comp hψ.continuous) w
  apply hn.ne'
  rw [integral_prod _ hi]
  apply integral_eq_zero_of_ae
  have ht : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 P), t ∈ Ioo 0 P := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ht, hi.prod_right_ae] with t ht hit
  have d := aligned_slice_zero eq src ha hψ hm hq hit (e ht)
  simp [profile, d, waveCurrent]

/-- Normalized waves on any positive duration obey both strict tests. -/
theorem normalized_spin_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hm : m ≠ 0) (hq : q ≠ 0)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P) :
    |∫ z, axialCurrent (profile ψ z) 3 ∂slab P| ≤
        (∫ z, |axialCurrent (profile ψ z) 3| ∂slab P) ∧
      (∫ z, |axialCurrent (profile ψ z) 3| ∂slab P) < P := by
  have h := (slab_charge hψ.continuous charge hp).2
  exact ⟨abs_integral_le_integral_abs, (movie_spin_strict eq src ha hψ hm hq
    (hp.trans_eq h.symm)).trans_eq h⟩

end Zitter.SelfField
