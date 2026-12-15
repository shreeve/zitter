/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FibreDensity

/-!
# One spherical shell determines the whole density

Use R = 1 + |x|². For either sign of the magnetic strength the
hypothesis only concerns R = 2. The axis follows by continuity.
In the normalized case even the constant shell value is forced.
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

private theorem positive_shell
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (ht : x 0 = t) : lossDen x ^ 2 * waveCurrent (ψ x) 0 = 4 * P := by
  apply off_axis_ext (f := fun w => lossDen w ^ 2 * waveCurrent (ψ w) 0) (h := fun _ => 4 * P)
    ((lossDen_smooth.continuous.pow 2).mul ((current_continuous 0).comp hψ.continuous))
    continuous_const _ ht
  intro w hw hx
  obtain ⟨s,hs⟩ := hopfOrbit_unit_sphere hx
  rw [← hopf_density_orbit hq hg hψ zero hi hw hx s, shell _ ((hopfOrbit_time w s).trans hw) hs,
    hs]
  norm_num

theorem hopf_shell_density
    (hq : q ≠ 0) (hg : g ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (ht : x 0 = t) : waveCurrent (ψ x) 0 = 4 * P * (lossDen x)⁻¹ ^ 2 := by
  have k : lossDen x ^ 2 * waveCurrent (ψ x) 0 = 4 * P := by
    rcases hg.lt_or_gt with p | p
    · have i : Integrable (fun y => waveCurrent (sectorFlip (ψ (slice t y))) 0) := by
        simpa only [flip_density] using hi
      have k := positive_shell (neg_ne_zero.mpr hq) (neg_pos.mpr p) (flip_smooth hψ)
        (hopf_flip_zero hψ zero) i (P := P)
        (fun w hw e => (flip_density _).trans (shell w hw e)) ht
      simpa only [flip_density] using k
    exact positive_shell hq p hψ zero hi shell ht
  rw [← k]
  have p := lossDen_pos x
  field_simp

theorem hopf_shell_charge
    (hq : q ≠ 0) (hg : g ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) :
    chargeAt ψ t = 4 * P * π ^ 2 := by
  have k (y : Space) : waveCurrent (ψ (slice t y)) 0 = 4 * P * radialWeight 1 y ^ 2 := by
    rw [hopf_shell_density hq hg hψ zero hi shell rfl, lossDen_slice]
  rw [← profile_charge]
  simp only [profile, k, integral_const_mul, radial_weight_moments.1]

theorem radial_shell_iff
    (hq : q ≠ 0) (hg : g ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) :
    RadialDensity ψ t ↔ ∃ P : ℝ, ∀ w : Spacetime,
      w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P := by
  constructor
  · intro h
    refine ⟨waveCurrent (ψ (slice t ![1,0,0])) 0, fun w hw e => h _ _ hw rfl ?_⟩
    rw [e]
    norm_num [lossDen, slice]
  rintro ⟨P,h⟩ x w hx hw e
  rw [hopf_shell_density hq hg hψ zero hi h hx, hopf_shell_density hq hg hψ zero hi h hw, e]

theorem radial_profile_iff
    (hq : q ≠ 0) (hg : g ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (charge : chargeAt ψ t = 1) :
    RadialDensity ψ t ↔ ∀ x : Spacetime, x 0 = t →
      waveCurrent (ψ x) 0 = waveCurrent (lossClock m x) 0 := by
  constructor
  · intro h x hx
    have hi := Integrable.of_integral_ne_zero (((profile_charge _ _).trans charge).trans_ne
      one_ne_zero)
    obtain ⟨P,k⟩ := (radial_shell_iff hq hg hψ zero hi).mp h
    have a := (hopf_shell_charge hq hg hψ zero hi k).symm.trans charge
    rw [hopf_shell_density hq hg hψ zero hi k hx, lossClock_density,
      eq_inv_of_mul_eq_one_left a]
  intro h x w hx hw e
  rw [h _ hx, h _ hw]
  exact radial_lossClock _ _ _ _ hx hw e

end Zitter.SelfField
