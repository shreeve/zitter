/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundRing

/-!
# The normalized spectrum for round density

One and only one angular speed survives. Projected distance
one is necessary and sufficient, even with the full requested
normalization on every time slice.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

open Polynomial
variable {p p' : Polynomial ℂ}

variable {ω s b : ℝ} {n : ℕ}

variable {γ : ℝ → Spacetime}

theorem round_ring_example (hq : q ≠ 0) (hg : |g| = 5) (hz : ‖z‖ = 1)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t)
    (e : 2 * m = ω) :
    ∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
        (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
        (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
        (∀ t, NullAt ψ (γ t)) := by
  let v := (1:ℂ) / z * 1
  let ψ := hopfMix m 1 0 0 v
  have a := (diagonal_unitary_iff 1 v).mpr
    ⟨norm_one,by simp [v,hz]⟩
  have b : ∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t := by
    intro t
    refine ⟨unitary_charge a m t,?_⟩
    intro x w h k d
    unfold ψ
    rw [unitary_density a,unitary_density a]
    exact radial_lossClock m t x w h k d
  have c (t) : NullAt ψ (γ t) := by
    obtain ⟨d,_,k⟩ := path t
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
    apply (diagonal_NullAt_iff one_ne_zero hn (ε := 1) (.inl rfl) m _).mpr
    exact .inl (by rw [d,e,k])
  rcases le_total 0 g with h|h
  · rw [abs_of_nonneg h] at hg
    rw [hg]
    exact ⟨ψ,hopfMix_smooth _ _ _ _ _,hopfMix_dirac hq _ _ _ _ _,hopfMix_zero hq _ _ _ _ _,b,c⟩
  rw [abs_of_nonpos h] at hg
  have s := hopfMix_smooth m 1 0 0 v
  have n := neg_ne_zero.mpr hq
  obtain ⟨p,w⟩ := hopf_flip_full (hopfMix_dirac n _ _ _ _ _) s (hopfMix_zero n _ _ _ _ _)
  rw [neg_neg,← hg,neg_neg] at p w
  exact ⟨_,flip_smooth s,p,w,fun t => ⟨(flip_charge ψ t).trans (b t).1,flip_radial (b t).2⟩,
    fun t => NullAt_flip.mpr (c t)⟩

theorem round_ring_spectrum (hm : 0 < m) (q g : ℝ)
    (path : ∀ t, γ t 0 = t ∧ hopfU (γ t) ≠ 0 ∧ hopfRatio (γ t) = ringPoint z ω t) :
    (∃ ψ : Spinor, ContDiff ℝ 2 ψ ∧ DiracMatrixA m 1 q (hopfPotential q g) ψ ∧
        (∀ x, spatialAction q (hopfPotential q g) ψ x = 0) ∧
        (∀ t, chargeAt ψ t = 1 ∧ RadialDensity ψ t) ∧
        0 < ω ∧ ∀ t, NullAt ψ (γ t)) ↔
    q ≠ 0 ∧ |g| = 5 ∧ 2 * m = ω ∧ ‖z‖ = 1 := by
  constructor
  · rintro ⟨ψ,hψ,e,v,b,hω,f⟩
    obtain ⟨c,r⟩ := b 0
    obtain ⟨hq,hg,w,a,_⟩ := round_ring_required hm e hψ v (c.trans_ne one_ne_zero) r path hω
      (s := 0) (Eventually.of_forall f).frequently
    exact ⟨hq,hg,w,a⟩
  rintro ⟨hq,hg,w,a⟩
  obtain ⟨ψ,hψ,e,v,b,f⟩ := round_ring_example hq hg a path w
  exact ⟨ψ,hψ,e,v,b,by rw [← w];positivity,f⟩

end Zitter.SelfField
