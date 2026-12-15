/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Darwin

/-!
# What a neutral tension can and cannot do for a circulating charge

Exploratory models in units ħ = c = 1. No claim of a self-consistent field solution.
The fixed spin projection J = 1/2, classical current moment and electric potential
averaging rule are inputs. The Darwin comparison uses the project's standard coefficient.
-/

noncomputable section

namespace Zitter.MassAndMoment

open MeasureTheory

/-- Toy energy for a uniform lightlike current carrying J = 1/2, plus neutral support
of energy κR. The support is assigned no angular momentum or charge. Only R is varied. -/
def energy (κ R : ℝ) : ℝ := 1 / (2 * R) + κ * R

/-- Without support, increasing the radius always lowers the energy. -/
theorem no_minimum_without_support {R : ℝ} (hR : 0 < R) :
    energy 0 (2 * R) < energy 0 R := by
  simp only [energy, zero_mul, add_zero]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The energy gap is an exact square for m² = 2κ, without a small-oscillation expansion. -/
theorem gap {κ m R : ℝ} (h : m ^ 2 = 2 * κ) (hR : 0 < R) :
    energy κ R - m = (m * R - 1) ^ 2 / (2 * R) := by
  unfold energy
  field_simp
  nlinarith [congrArg (fun a : ℝ => a * R ^ 2) h]

/-- The minimum for a given positive support coefficient is m = √(2κ), attained
only at R = 1/m. Every positive mass is obtainable by choosing κ = m²/2. -/
theorem radial_minimum {κ m : ℝ} (hm : 0 < m) (h : m ^ 2 = 2 * κ) :
    ∀ R : ℝ, 0 < R → m ≤ energy κ R ∧ (energy κ R = m ↔ R = 1 / m) := by
  intro R hR
  rw [← sub_nonneg, ← sub_eq_zero, gap h hR]
  refine ⟨by positivity, ?_⟩
  rw [div_eq_zero_iff, or_iff_left (by positivity : 2 * R ≠ 0), sq_eq_zero_iff,
    sub_eq_zero, eq_div_iff hm.ne', mul_comm]

/-- A tension can accommodate any positive mass. Thus stabilization alone makes
no numerical prediction until κ has an independent origin. -/
theorem any_mass {m : ℝ} (hm : 0 < m) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ R : ℝ, 0 < R →
      m ≤ energy κ R ∧ (energy κ R = m ↔ R = 1 / m) :=
  ⟨m ^ 2 / 2, by positivity, radial_minimum hm (by ring)⟩

/-- At equilibrium half the mass is in the neutral support. For nonzero charge q,
the light-speed loop moment qR/2 equals g q/(4m) exactly at g = 2. The coefficient
of the Laplacian from classical isotropic sampling is then 4/3 of Dirac's. -/
theorem moment_and_smear {κ m R q : ℝ} (hm : 0 < m) (hR : 0 < R) (hq : q ≠ 0)
    (h : m ^ 2 = 2 * κ) (he : energy κ R = m) :
    κ * R = m / 2 ∧ (∀ g : ℝ, q * R / 2 = g * q / (4 * m) ↔ g = 2) ∧
      R ^ 2 / 6 = 4 / 3 * Zitter.diracDarwin 1 m := by
  rw [((radial_minimum hm h R hR).2.mp he)]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    nlinarith
  · intro g
    field_simp
    constructor <;> intro e <;> linarith
  · unfold Zitter.diracDarwin
    field_simp
    ring

/-! ## Shape-independent obstruction -/

/-- Coordinates are in units of 1/(2m) about the chosen centre. The signed magnetic
moment contribution is L = x v_y - y v_x. The right side separates variation in L,
out-of-plane displacement, transverse speed deficit and radial flow. -/
theorem deficit (x y z u v g : ℝ) :
    x ^ 2 + y ^ 2 + z ^ 2 + g ^ 2 - 2 * g * (x * v - y * u) =
    (x * v - y * u - g) ^ 2 + z ^ 2 +
      (x ^ 2 + y ^ 2) * (1 - u ^ 2 - v ^ 2) + (x * u + y * v) ^ 2 := by ring

/-- For any normalized same-sign distribution of classical charge, transverse speed
at most one, and spin projection 1/2, the magnetic factor g and the ratio D of the
isotropic charge-smearing coefficient to the Dirac Darwin coefficient obey g² ≤ 3D.
The probability measure can include time averaging. No dynamics or shape is assumed. -/
theorem moment_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x y z u v : Ω → ℝ) (speed : ∀ a, u a ^ 2 + v a ^ 2 ≤ 1)
    (hi : Integrable (fun a => x a * v a - y a * u a) P)
    (hr : Integrable (fun a => x a ^ 2 + y a ^ 2 + z a ^ 2) P)
    {g D : ℝ} (hg : (∫ a, x a * v a - y a * u a ∂P) = g)
    (hD : (∫ a, x a ^ 2 + y a ^ 2 + z a ^ 2 ∂P) = 3 * D) : g ^ 2 ≤ 3 * D := by
  have h := integral_mono (hi.const_mul (2 * g)) (hr.add (integrable_const (g ^ 2))) (by
    intro a
    change 2 * g * (x a * v a - y a * u a) ≤ x a ^ 2 + y a ^ 2 + z a ^ 2 + g ^ 2
    rw [← sub_nonneg, deficit]
    have hs : 0 ≤ 1 - u a ^ 2 - v a ^ 2 := by linarith [speed a]
    positivity)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hr (integrable_const _), hg, hD, integral_const] at h
  simp only [probReal_univ, one_smul] at h
  linarith

/-- The geometric bound excludes the pair of leading Dirac values g = 2, D = 1. -/
theorem incompatible {g D : ℝ} (h : g ^ 2 ≤ 3 * D) (hg : g = 2) : 4 / 3 ≤ D ∧ D ≠ 1 := by
  subst g
  constructor <;> norm_num at h ⊢ <;> linarith

end Zitter.MassAndMoment
