/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScaleStress
import Zitter.AxialMoment

/-!
# Rulers, spin and current moments under a change of mass

These are slice observables about the specified coordinate origin.
The current dipole omits the factor q/2. The angular momentum includes
the Dirac spin since the matter stress used here is unsymmetrized.
All integrals come with an equivalence of integrability conditions.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {r : ℝ}

/-- Any spatial test of the number current in matched coordinates.
A ball test, for example, may be centered anywhere in these coordinates. -/
theorem dilate_current_test (hr : 0 < r) (ψ : Spinor) (t : ℝ) (i : Fin 4)
    (w : Space → ℝ) :
    let f := fun x => w x * waveCurrent (ψ (slice (r*t) x)) i
    let g := fun x => w (r • x) * waveCurrent (dilateWave r ψ (slice t x)) i
    (Integrable g ↔ Integrable f) ∧ (∫ x, g x) = ∫ x, f x := by
  have h (x : Space) : w (r • x) * waveCurrent (dilateWave r ψ (slice t x)) i =
      r^3 * 1 * (w (r • x) * waveCurrent (ψ (slice (r*t) (r • x))) i) := by
    rw [dilate_current hr, smul_slice, Pi.smul_apply, smul_eq_mul]
    ring
  simpa only [one_mul] using dilate_integral
    (f := fun x => w x * waveCurrent (ψ (slice (r*t) x)) i) hr one_ne_zero h

/-- At the same time in mass units, any spatial window in those
units contains the same amount of charge. The weight can take signs. -/
theorem mass_window (hr : 0 < r) (hm : 0 < m) (ψ : Spinor) (u : ℝ) (w : Space → ℝ) :
    (∫ x, w ((r*m) • x) * waveCurrent (dilateWave r ψ (slice (u/(r*m)) x)) 0) =
    ∫ x, w (m • x) * waveCurrent (ψ (slice (u/m) x)) 0 := by
  have h := (dilate_current_test hr ψ (u/(r*m)) 0 (fun x => w (m • x))).2
  simpa only [smul_smul, mul_comm m r, show r * (u/(r*m)) = u/m by field_simp] using h

/-- z component of x × j. The current dipole in charge units is
q/2 times the integral of this quantity. -/
def dipoleDensity (ψ : Spinor) (t : ℝ) (x : Space) : ℝ :=
  x 0 * waveCurrent (ψ (slice t x)) 2 - x 1 * waveCurrent (ψ (slice t x)) 1

/-- Local intrinsic z spin in units of ħ. -/
def spinProjection (u : Col) : ℝ := (star u ⬝ᵥ sigmaZ u).re / 2

/-- z angular momentum about the origin, including the field contribution. -/
def angularDensity (q : ℝ) (a : Pot) (ψ : Spinor) (t : ℝ) (x : Space) : ℝ :=
  x 0 * totalStress q a ψ 0 2 t x - x 1 * totalStress q a ψ 0 1 t x +
    spinProjection (ψ (slice t x))

theorem dipole_eq_moment (ψ : Spinor) (t : ℝ) (x : Space) :
    dipoleDensity ψ t x =
      (star (ψ (slice t x)) ⬝ᵥ momentZ (WithLp.toLp 2 x) (ψ (slice t x))).re := by
  rw [moment_current]
  rfl

theorem dilate_dipole (hr : 0 < r) (ψ : Spinor) (t : ℝ) :
    (Integrable (dipoleDensity (dilateWave r ψ) t) ↔ Integrable (dipoleDensity ψ (r*t))) ∧
    (∫ x, dipoleDensity (dilateWave r ψ) t x) = r⁻¹ * ∫ x, dipoleDensity ψ (r*t) x := by
  apply dilate_integral hr (inv_ne_zero hr.ne')
  intro x
  simp only [dipoleDensity, dilate_current hr, smul_slice, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem spinProjection_smul (u : Col) (c : ℝ) :
    spinProjection (c • u) = c^2 * spinProjection u := by
  have s : sigmaZ (c • u) = c • sigmaZ u := by
    funext i
    fin_cases i <;> simp [sigmaZ]
  rw [spinProjection, s, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, spinProjection]
  ring

theorem dilate_spin (hr : 0 < r) (ψ : Spinor) (x : Spacetime) :
    spinProjection (dilateWave r ψ x) = r^3 * spinProjection (ψ (r • x)) := by
  rw [dilateWave, spinProjection_smul, mul_pow, Real.sq_sqrt hr.le, pow_succ r 2]

theorem dilate_spin_integral (hr : 0 < r) (ψ : Spinor) (t : ℝ) :
    let f := fun x => spinProjection (ψ (slice (r*t) x))
    let g := fun x => spinProjection (dilateWave r ψ (slice t x))
    (Integrable g ↔ Integrable f) ∧ (∫ x, g x) = ∫ x, f x := by
  have h (x : Space) : spinProjection (dilateWave r ψ (slice t x)) =
      r^3 * 1 * spinProjection (ψ (slice (r*t) (r • x))) := by
    rw [dilate_spin hr, smul_slice, mul_one]
  simpa only [one_mul] using dilate_integral
    (f := fun x => spinProjection (ψ (slice (r*t) x))) hr one_ne_zero h

theorem dilate_angular (ha : Differentiable ℝ a) (hψ : Differentiable ℝ ψ)
    (hr : 0 < r) (q t : ℝ) :
    let f := angularDensity q a ψ (r*t)
    let g := angularDensity q (dilatePotential r a) (dilateWave r ψ) t
    (Integrable g ↔ Integrable f) ∧ (∫ x, g x) = ∫ x, f x := by
  have h (x : Space) : angularDensity q (dilatePotential r a) (dilateWave r ψ) t x =
      r^3 * 1 * angularDensity q a ψ (r*t) (r • x) := by
    simp only [angularDensity, dilate_stress ha hψ hr, dilate_spin hr, smul_slice,
      Pi.smul_apply, smul_eq_mul]
    ring
  simpa only [one_mul] using dilate_integral hr one_ne_zero h

end Zitter.SelfField
