/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfMoment

/-!
# Helicity and energy for the Hopf magnetic field

Use the convention of Dunne and Min, arXiv:0808.2991, (2)–(5).
Their potential is q times ours. The dimensionless Chern–Simons
number in this specified gauge is q²/(16π²) times the integral
of A · B. The amplitude g of the field is arbitrary here. This
calculation by itself places no restriction on g.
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
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}
open Real
variable {g : ℝ}

/-- A · B in the prescribed gauge, with B the curl of the upper
spatial components of the four-potential. -/
def helicityDensity (a : Pot) (x : Spacetime) : ℝ :=
  -(a x 1 * strength a 2 3 x + a x 2 * strength a 3 1 x + a x 3 * strength a 1 2 x)

/-- Vary the amplitude, independent of the inverse length used for
spatial dilation. g = 3 gives the original potential. -/
def hopfPotential (q g : ℝ) (x : Spacetime) : Spacetime := (g / 3) • lossPotential q x

theorem hopfPotential_examples (q : ℝ) :
    hopfPotential q 0 = 0 ∧ hopfPotential q 3 = lossPotential q := by
  constructor <;> funext x <;> simp [hopfPotential]

theorem hopfPotential_smooth (hq : q ≠ 0) (g : ℝ) :
    ContDiff ℝ 2 (hopfPotential q g) := (lossPotential_smooth hq).const_smul _

theorem hopf_strength (hq : q ≠ 0) (g : ℝ) (x : Spacetime) (i j : Fin 4) :
    strength (hopfPotential q g) i j x = (g/3) * strength (lossPotential q) i j x := by
  have e (i : Fin 4) : firstD (hopfPotential q g) i x =
      (g/3) • firstD (lossPotential q) i x := by
    simpa only [one_smul, mul_one] using! dilate_firstD
      ((lossPotential_smooth hq).differentiable (by decide)) (g/3) 1 x i
  rw [strength, e, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, strength]
  ring

theorem loss_helicity_density (hq : q ≠ 0) (x : Spacetime) :
    helicityDensity (lossPotential q) x = (36 / q^2) * (lossDen x)⁻¹ ^ 3 := by
  obtain ⟨u,v,w⟩ := loss_magnetic hq x
  have e := lossAxis_length x
  simp only [Fin.sum_univ_three, Fin.reduceSucc] at e
  rw [helicityDensity, u, v, w]
  simp only [lossPotential, Pi.smul_apply, smul_eq_mul]
  have pos := lossDen_pos x
  field_simp
  nlinarith only [e]

theorem hopf_helicity (hq : q ≠ 0) (g t : ℝ) :
    (∫ y, helicityDensity (hopfPotential q g) (slice t y)) = g^2 * π^2 / q^2 := by
  have e (x) : helicityDensity (hopfPotential q g) x =
      (g/3)^2 * helicityDensity (lossPotential q) x := by
    rw [helicityDensity, hopf_strength hq, hopf_strength hq, hopf_strength hq, helicityDensity]
    simp only [hopfPotential, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [e, loss_helicity_density hq, lossDen_slice, integral_const_mul,
    radial_weight_moments.2.1]
  ring

theorem helicityDensity_examples : helicityDensity 0 0 = 0 ∧
    helicityDensity (lossPotential 1) 0 = 36 := by
  constructor
  · simp [helicityDensity]
  rw [loss_helicity_density one_ne_zero]
  norm_num [lossDen]

theorem hopf_energy (hq : q ≠ 0) (g t : ℝ) :
    (∫ y, radiationStress (hopfPotential q g) 0 0 (slice t y)) = g^2 * π^2 / q^2 := by
  have h (x) := radiationStress_homogeneous (hopf_strength hq g x) 0 0
  simp_rw [h, integral_const_mul, loss_energy hq]
  ring

theorem dilate_helicity (ha : Differentiable ℝ a) (hr : 0 < r) (t : ℝ) :
    let f := fun y => helicityDensity a (slice (r * t) y)
    let v := fun y => helicityDensity (dilatePotential r a) (slice t y)
    (Integrable v ↔ Integrable f) ∧ (∫ y, v y) = ∫ y, f y := by
  intro f v
  have e (x : Space) : v x = r^3 * 1 * f (r • x) := by
    simp only [v, f, helicityDensity, dilate_strength ha, dilatePotential,
      Pi.smul_apply, smul_eq_mul, smul_slice]
    ring
  simpa only [one_mul] using dilate_integral hr one_ne_zero e

theorem dilate_magnetic_energy (ha : Differentiable ℝ a) (hr : 0 < r) (t : ℝ) :
    (∫ y, radiationStress (dilatePotential r a) 0 0 (slice t y)) =
      r * ∫ y, radiationStress a 0 0 (slice (r * t) y) := by
  have e (x : Space) : radiationStress (dilatePotential r a) 0 0 (slice t x) =
      r^3 * r * radiationStress a 0 0 (slice (r * t) (r • x)) := by
    rw [dilate_radiation ha, smul_slice, pow_succ r 3]
  exact (dilate_integral (f := fun y => radiationStress a 0 0 (slice (r * t) y)) hr hr.ne' e).2

/-- The Chern–Simons number is independent of the inverse length r.
The field energy in these units grows in proportion to r. -/
theorem hopf_scaled_integrals (hq : q ≠ 0) (hr : 0 < r) (g t : ℝ) :
    let a := dilatePotential r (hopfPotential q g)
    (∫ y, radiationStress a 0 0 (slice t y)) = r * (g^2 * π^2 / q^2) ∧
    (∫ y, helicityDensity a (slice t y)) = g^2 * π^2 / q^2 ∧
    q^2 / (16*π^2) * (∫ y, helicityDensity a (slice t y)) = g^2 / 16 := by
  have h := (hopfPotential_smooth hq g).differentiable (by decide)
  dsimp only
  rw [dilate_magnetic_energy h hr, (dilate_helicity h hr t).2, hopf_energy hq, hopf_helicity hq]
  refine ⟨rfl, rfl, ?_⟩
  field_simp

/-- A dimensionless identity for this field geometry, conditional on
a normalized wave with static density and signed speed b along the
unit Hopf field. At unit peak speed the product is the helicity up
to sign. There is no mass or length on the right. -/
theorem hopf_dipole_energy (hq : q ≠ 0) (hr : 0 < r)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 1 ψ)
    (charge : chargeAt ψ (r * t) = 1)
    (ht : ∀ y, firstD (fun z => waveCurrent (ψ z) 0) 0 (slice (r * t) y) = 0)
    (flow : ∀ y (i : Fin 3), waveCurrent (ψ (slice (r * t) y)) i.succ =
      b * waveCurrent (ψ (slice (r * t) y)) 0 * lossAxis (slice (r * t) y) i.succ /
        lossDen (slice (r * t) y)) :
    let a := dilatePotential r (hopfPotential q g)
    let D := ∫ y, dipoleDensity (dilateWave r ψ) t y
    let E := ∫ y, radiationStress a 0 0 (slice t y)
    let H := ∫ y, helicityDensity a (slice t y)
    D = b/r ∧ D*E = b*H ∧ q^2/(16*π^2) * (D*E) = b * (g^2/16) := by
  have hi : Integrable (fun y => waveCurrent (ψ (slice (r * t) y)) 0) :=
    Integrable.of_integral_ne_zero (((profile_charge ψ (r * t)).trans charge).trans_ne one_ne_zero)
  have h := (hopf_dipole eq hψ hi ht flow).2
  obtain ⟨e,p,_⟩ := hopf_scaled_integrals hq hr g t
  dsimp only
  rw [(dilate_dipole hr ψ t).2, h, charge, e, p]
  constructor
  · ring
  constructor <;> field_simp

end Zitter.SelfField
