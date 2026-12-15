/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.RoundSpectrum

/-!
# Every round solution at the second strength is a unitary pair

The only density input is uniformity on the distinguished shell
at one time, with unit charge on that slice. The spatial equation
and the full time equation supply the global linear form.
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

theorem hopf_density_static
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (s r : ℝ) (y : Space) :
    waveCurrent (ψ (slice s y)) 0 = waveCurrent (ψ (slice r y)) 0 := by
  have d := hψ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have c := ((smooth_current 0).comp d).differentiable one_ne_zero
  have h (t : ℝ) : HasDerivAt (fun u => waveCurrent (ψ (slice u y)) 0) 0 t := by
    have p := zero (slice t y)
    rw [spatialAction_time eq (d.differentiable one_ne_zero), sub_eq_zero] at p
    have b := rate_density (c := 0) (d := m) (q := q) (a := hopfPotential q g)
      (x := slice t y) d (by rw [zero_smul, zero_add, p])
    have e := slice_time c t y
    change HasDerivAt (fun u => waveCurrent (ψ (slice u y)) 0)
      (firstD (fun z => waveCurrent (ψ z) 0) 0 (slice t y)) t at e
    rwa [b] at e
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) s r

theorem hopf_charge_static
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (s r : ℝ) : chargeAt ψ s = chargeAt ψ r := by
  rw [← profile_charge, ← profile_charge]
  simp only [profile, hopf_density_static eq hψ zero s r]

theorem hopfPair_constant (p r : Polynomial ℂ) (m : ℝ) :
    hopfPair 0 p r m = lossWave m (p.coeff 0) (r.coeff 0) := by
  funext x
  simp [hopfPair, hopfForm]

theorem hopfPair_linear (p r : Polynomial ℂ) (m : ℝ) :
    hopfPair 1 p r m = hopfMix m (π*p.coeff 0) (π*p.coeff 1) (π*r.coeff 0) (π*r.coeff 1) := by
  have k (p : Polynomial ℂ) (x : Spacetime) :
      hopfLinear (π*p.coeff 0) (π*p.coeff 1) x / π = hopfForm 1 p x := by
    have a := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    simp [hopfLinear, hopfForm, Finset.sum_range_succ]
    field_simp
  funext x
  rw [hopfPair, hopfMix_apply, k, k]

theorem hopf_three_shape (hq : q ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q 3) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q 3) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) : ∃ a b : ℂ, ψ = lossWave m a b := by
  have c := (hopf_charge_static eq hψ zero 0 t).trans_ne charge
  have i := Integrable.of_integral_ne_zero ((profile_charge _ _).trans_ne c)
  have b := (hopf_pair_classification hq m 0 ψ).mp
  simp only [Nat.cast_zero, mul_zero, add_zero] at b
  obtain ⟨⟨p,r⟩,⟨_,_,e⟩,_⟩ := b ⟨hψ,eq,zero,i⟩
  exact ⟨_,_,e.trans (hopfPair_constant p r m)⟩

theorem hopf_five_shape (hq : q ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q 5) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q 5) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0) : ∃ a b c d : ℂ, ψ = hopfMix m a b c d := by
  have c := (hopf_charge_static eq hψ zero 0 t).trans_ne charge
  have i := Integrable.of_integral_ne_zero ((profile_charge _ _).trans_ne c)
  have b := (hopf_pair_classification hq m 1 ψ).mp
  rw [show (3 + 2 * ↑(1:ℕ) : ℝ) = 5 by norm_num] at b
  obtain ⟨⟨p,r⟩,⟨_,_,e⟩,_⟩ := b ⟨hψ,eq,zero,i⟩
  exact ⟨_,_,_,_,e.trans (hopfPair_linear p r m)⟩

theorem hopf_five_round
    (eq : DiracMatrixA m 1 q (hopfPotential q 5) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q 5) ψ x = 0)
    (charge : chargeAt ψ t = 1)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) :
    ∃ a b c d : ℂ, !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ ψ = hopfMix m a b c d := by
  have z (y) := zero (slice t y)
  have hq := (hopf_amplitude hψ z (charge.trans_ne one_ne_zero)).1
  have h : (5:ℝ) ≠ 0 := by norm_num
  have i := Integrable.of_integral_ne_zero (((profile_charge _ _).trans charge).trans_ne
    one_ne_zero)
  have r := (radial_shell_iff hq h hψ z i).mpr ⟨P,shell⟩
  have e := (radial_profile_iff (m := m) hq h hψ z charge).mp r
  obtain ⟨a,b,c,d,p⟩ := hopf_five_shape hq eq hψ zero (charge.trans_ne one_ne_zero)
  refine ⟨a,b,c,d,(hopfMix_round_iff m t a b c d).mp (fun y => ?_),p⟩
  rw [← p]
  exact e _ rfl

end Zitter.SelfField
