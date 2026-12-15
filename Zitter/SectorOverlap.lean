/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LocalClock

/-!
# The observable phase between the upper and lower components

The complex scalar formed from the two two-component columns
removes the common phase. Its real and imaginary parts rotate at
the relative rate, even if that common phase varies in space and time.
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
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}

/-- Hermitian overlap of the two two-component columns. -/
def sectorOverlap (u : Col) : ℂ := star (u 0) * u 2 + star (u 1) * u 3

theorem sectorOverlap_examples :
    sectorOverlap ![1,0,0,1] = 0 ∧ sectorOverlap ![1,0,1,0] = 1 ∧
    sectorOverlap ![1,0,Complex.I,0] = Complex.I := by simp [sectorOverlap]

theorem sectorOverlap_smooth : ContDiff ℝ 2 sectorOverlap := by
  have h (i : Fin 4) : ContDiff ℝ 2 (fun u : Col => star (u i)) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) i)
  exact ((h 0).mul (contDiff_apply ℝ (fun _ => ℂ) 2)).add
    ((h 1).mul (contDiff_apply ℝ (fun _ => ℂ) 3))

theorem slice_time {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Spacetime → V} (hf : Differentiable ℝ f) (t : ℝ) (y : Space) :
    HasDerivAt (fun s => f (slice s y)) (firstD f 0 (slice t y)) t := by
  have h : HasDerivAt (fun s => slice s y) (basis 0) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_id' t
    · simpa [slice, basis] using hasDerivAt_const t (y 0)
    · simpa [slice, basis] using hasDerivAt_const t (y 1)
    · simpa [slice, basis] using hasDerivAt_const t (y 2)
  exact (hf _).hasFDerivAt.comp_hasDerivAt _ h

theorem interval_static {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (h : ∀ s ∈ Ioo 0 P, HasDerivAt f 0 s)
    (ht : t ∈ Ioo 0 P) (hr : r ∈ Ioo 0 P) : f t = f r :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
    (fun {_} hs => (h _ hs).deriv) ht hr

theorem rate_velocity (p : kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x)) :
    firstD ψ 0 x =
      (-Complex.I) • ((c + q * η 0 * a x 0) • ψ x + d • β₀.mulVec (ψ x)) := by
  have h : Complex.I • firstD ψ 0 x =
      (c + q * η 0 * a x 0) • ψ x + d • β₀.mulVec (ψ x) := by
    rw [show Complex.I • firstD ψ 0 x = kineticColumn q a ψ 0 x + (q * η 0 * a x 0) • ψ x
      from (sub_add_cancel _ _).symm, p]
    module
  rw [← h, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private theorem overlap_velocity (u : Col) (b m : ℝ) :
    let v := (-Complex.I) • (b • u + m • β₀.mulVec u)
    star (v 0) * u 2 + star (u 0) * v 2 +
    (star (v 1) * u 3 + star (u 1) * v 3) =
      (↑(2*m) * Complex.I) * sectorOverlap u := by
  simp only [Pi.smul_apply, Pi.add_apply]
  simp [sectorOverlap, β₀, CorrelationCircle.B, standardCoeffs, dotProduct,
    Fin.sum_univ_four, Complex.real_smul]
  ring

theorem overlap_line (hψ : Differentiable ℝ ψ) (p : kineticColumn q a ψ 0 (slice t y) =
      c • ψ (slice t y) + d • β₀.mulVec (ψ (slice t y))) :
    HasDerivAt (fun s => sectorOverlap (ψ (slice s y)))
      ((↑(2*d) * Complex.I) * sectorOverlap (ψ (slice t y))) t := by
  have h := hasDerivAt_pi.mp (slice_time hψ t y)
  have w := ((h 0).star.mul (h 2)).add ((h 1).star.mul (h 3))
  rw [rate_velocity p, overlap_velocity] at w
  exact w

/-- A pointwise law on an interval gives exact rotation of this
complex scalar, with no choice of a differentiable common shift. -/
theorem overlap_turn (hψ : Differentiable ℝ ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (hr : r ∈ Ioo 0 P) (y : Space) :
    sectorOverlap (ψ (slice t y)) =
      Complex.exp (↑(2*d*(t-r)) * Complex.I) * sectorOverlap (ψ (slice r y)) := by
  let w := ↑(2*d) * Complex.I
  let z (s : ℝ) := sectorOverlap (ψ (slice s y))
  have h (s) (hs : s ∈ Ioo 0 P) :
      HasDerivAt (fun v : ℝ => Complex.exp (-w * v) * z v) 0 s := by
    obtain ⟨b,p⟩ := rate (slice s y) hs
    have d : HasDerivAt z (w * z s) s := overlap_line hψ p
    have e := (((hasDerivAt_id' s).ofReal_comp.const_mul (-w)).cexp).mul d
    rw [show Complex.exp (-w * (s:ℂ)) * (-w * (↑(1:ℝ))) * z s +
        Complex.exp (-w * s) * (w * z s) = 0 by push_cast; ring] at e
    exact e
  have k := interval_static h ht hr
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-w * (t:ℂ)))
  change Complex.exp _ * z t = _
  rw [k, ← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold w
  push_cast
  ring

end Zitter.SelfField
