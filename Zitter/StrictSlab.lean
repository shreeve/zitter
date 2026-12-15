/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.NoFixedRates
import Zitter.ChargeGap
import Zitter.StrictEnergy

/-!
# No saturation of the mean scalar or of a kinetic rate

A whole time slab lets us turn almost-everywhere identities into
local ones in space-time. The no-fixed-rates theorem applies on
the interior. No recurrence or energy integrability enters.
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

variable {s t : ℝ}

private theorem inside_slab {M : Spacetime → Prop}
    (ht : t ∈ Ioo 0 P) (h : ∀ t ∈ Ioo 0 P, ∀ x, M (slice t x)) (x : Space) :
    ∀ᶠ y in 𝓝 (slice t x), M y := by
  have c : Continuous (fun y : Spacetime => y 0) := continuous_apply _
  have e : ∀ᶠ y in 𝓝 (slice t x), y 0 ∈ Ioo 0 P :=
    c.continuousAt (isOpen_Ioo.mem_nhds ht)
  filter_upwards [e] with y hy
  have z : slice (y 0) (fun i => y i.succ) = y := by funext i; fin_cases i <;> rfl
  exact z ▸ h (y 0) hy (fun i => y i.succ)

open scoped ComplexOrder in
private theorem density_zero {u : Col} (e : waveCurrent u 0 = 0) : u = 0 := by
  apply dotProduct_star_self_eq_zero.mp
  apply Complex.ext
  · exact e
  have h := congrArg Complex.im (Matrix.star_dotProduct u u)
  simp only [Complex.star_def, Complex.conj_im] at h
  simp only [Complex.zero_im]
  linarith only [h]

/-- Zero integrated squared norm implies local vanishing throughout
the open slab, including points on any spatial nodal set. -/
theorem slab_local_zero {χ : Spinor} (hc : Continuous χ)
    (hi : Integrable (fun z => waveCurrent (profile χ z) 0) (slab P))
    (zero : (∫ z, waveCurrent (profile χ z) 0 ∂slab P) = 0)
    (ht : t ∈ Ioo 0 P) (x : Space) :
    ∀ᶠ y in 𝓝 (slice t x), χ y = 0 := by
  let f z := waveCurrent (profile χ z) 0
  have cf : Continuous f := (current_continuous 0).comp (profile_continuous hc)
  have nf : 0 ≤ f := fun _ => density_nonneg _
  have ae : f =ᵐ[slab P] 0 := (integral_eq_zero_iff_of_nonneg nf hi).mp zero
  have es : slab P = (volume.prod volume).restrict (Ioc 0 P ×ˢ (univ : Set Space)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [es] at ae
  have h : f =ᵐ[(volume.prod volume).restrict (Ioo 0 P ×ˢ (univ : Set Space))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl) ae
  refine inside_slab (M := fun y => χ y = 0) ht ?_ x
  intro r hr y
  have e := Measure.eqOn_open_of_ae_eq h (isOpen_Ioo.prod isOpen_univ)
    cf.continuousOn continuous_zero.continuousOn (show (r,y) ∈ _ from ⟨hr, mem_univ _⟩)
  exact density_zero (u := χ (slice r y)) e

/-- The mean scalar stays strictly between −1 and 1 on every
positive-duration slab for either charge sign and any mass. -/
theorem mean_scalar_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    (sc : (∫ z, scalarDensity (profile ψ z) ∂slab P) / P = s) :
    0 < 1 - s^2 := by
  refine (speed_scalar hψ.continuous charge hp sc).1.lt_of_ne ?_
  intro e
  have hs : s = 1 ∨ s = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    linarith only [e]
  have sat {r : ℝ} := scalar_saturation (t := r) hψ.continuous charge hp hs
    (((div_eq_iff hp.ne').mp sc).trans (mul_comm s P))
  have beta {r : ℝ} (hr : r ∈ Ioo 0 P) (x : Space) :
      ∀ᶠ y in 𝓝 (slice r x), β₀.mulVec (ψ y) = s • ψ y :=
    inside_slab (M := fun y => β₀.mulVec (ψ y) = s • ψ y)
      hr (fun _ h z => beta_extreme hs (sat h z)) x
  apply no_fixed_rates eq src ha hψ hq (charge (P/2)) 0 m
  intro x
  refine inside_slab (P := P) (M := fun y => kineticColumn q a ψ 0 y =
    (0:ℝ) • ψ y + m • β₀.mulVec (ψ y)) ⟨by positivity, by linarith⟩ ?_ x
  intro r hr y
  rw [zero_smul, zero_add]
  exact pure_kinetic_time eq (hψ.differentiable (by decide)) (beta hr y)

end Zitter.SelfField
