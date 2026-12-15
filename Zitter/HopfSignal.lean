/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SectorCoherence
import Zitter.HopfSpectrum

/-!
# The dipole of an arbitrary spatial Hopf zero mode

Spin alignment supplies the local direction. The coefficient of
that direction need not be spatially constant and may switch sign.
After integration the coefficient is the real part of the complex
overlap, with orientation determined by the sign of g.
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

theorem flip_overlap (u : Col) : sectorOverlap (sectorFlip u) = sectorOverlap u := by
  simp [sectorOverlap, sectorFlip]
  ring

theorem flip_flow (u : Col) (i : Fin 3) :
    waveCurrent (sectorFlip u) i.succ = -waveCurrent u i.succ := by
  fin_cases i <;> simp [sectorFlip, waveCurrent, A, standardCoeffs, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

private theorem positive_moment
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (y : Space) :
    dipoleDensity ψ t y + waveCurrent (ψ (slice t y)) 3 =
      -(2 * sectorOverlap (ψ (slice t y))).re := by
  have w := hopf_spin_alignment hq hg hψ zero hi y
  obtain ⟨z,v,h⟩ := (lossSeed_iff (slice t y) (ψ (slice t y))).mpr w
  have u (i : Fin 3) := lossSeed_current z v (slice t y) i
  have a := u 0
  have b := u 1
  have c := u 2
  simp only [Fin.reduceSucc] at a b c
  rw [dipoleDensity, h, b, a, c, lossSeed_overlap, Complex.mul_re (2 : ℂ),
    Complex.mul_re (star z * v), Complex.ofReal_re, Complex.ofReal_im]
  simp only [Complex.re_ofNat, Complex.im_ofNat]
  linear_combination -2 * (star z * v).re * loss_axis_moment t y

/-- Moment density plus the longitudinal current. The formula
also holds for waves with no constant ratio between their halves. -/
theorem hopf_moment_identity (hq : q ≠ 0) (hg : g ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (y : Space) :
    dipoleDensity ψ t y + waveCurrent (ψ (slice t y)) 3 =
      -Real.sign g * (2 * sectorOverlap (ψ (slice t y))).re := by
  rcases hg.lt_or_gt with p|p
  · have i : Integrable (fun y => waveCurrent (sectorFlip (ψ (slice t y))) 0) := by
      simpa only [flip_density] using hi
    have h := positive_moment (neg_ne_zero.mpr hq) (neg_pos.mpr p) (flip_smooth hψ)
      (hopf_flip_zero hψ zero) i y
    have k (j : Fin 3) := flip_flow (ψ (slice t y)) j
    simp only [dipoleDensity, flip_overlap] at h
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    simp only [Fin.reduceSucc] at k0 k1 k2
    rw [k0, k1, k2] at h
    rw [dipoleDensity, Real.sign_of_neg p]
    linear_combination -h
  rw [Real.sign_of_pos p, neg_one_mul]
  exact positive_moment hq p hψ zero hi y

theorem hopf_dipole_overlap (hq : q ≠ 0) (hg : g ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) :
    Integrable (dipoleDensity ψ t) ∧
    (∫ y, dipoleDensity ψ t y) = -Real.sign g * (integratedOverlap ψ t).re := by
  have d := hψ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have b (y) : firstD (fun z => waveCurrent (ψ z) 0) 0 (slice t y) = 0 := by
    have h := zero y
    rw [spatialAction_time eq (d.differentiable one_ne_zero), sub_eq_zero] at h
    apply rate_density (c := 0) (d := m) (q := q) (a := hopfPotential q g) d
    rw [zero_smul, zero_add, h]
  have w : dipoleDensity ψ t = fun y =>
      -Real.sign g * (2 * sectorOverlap (ψ (slice t y))).re -
        waveCurrent (ψ (slice t y)) 3 :=
    funext fun y => eq_sub_of_add_eq (hopf_moment_identity hq hg hψ zero hi y)
  have oi := overlap_integrable hψ.continuous hi
  have i : Integrable (fun y => (2 * sectorOverlap (ψ (slice t y))).re) := oi.re
  have r : (∫ y, (2 * sectorOverlap (ψ (slice t y))).re) = (integratedOverlap ψ t).re :=
    integral_re oi
  have j : Integrable (fun y => waveCurrent (ψ (slice t y)) 3) :=
    current_component_integrable hψ.continuous hi 2
  rw [w]
  refine ⟨(i.const_mul _).sub j, ?_⟩
  have m0 := static_mean_current eq d hi b 2
  simp only [Fin.reduceSucc] at m0
  rw [integral_sub (i.const_mul _) j, integral_const_mul, r, m0, sub_zero]

/-- Sharp bound for arbitrary mixtures of modes. Equality at a
given instant requires the two sectors to agree up to a single real
sign at all points on that slice. -/
theorem hopf_dipole_sharp (hq : q ≠ 0) (hg : g ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (charge : chargeAt ψ t = 1) :
    let D := ∫ y, dipoleDensity ψ t y
    |D| ≤ 1 ∧ (|D| = 1 ↔ ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      ∀ y,
        let u := ψ (slice t y)
        u 2 = c * u 0 ∧ u 3 = c * u 1) := by
  have hi := Integrable.of_integral_ne_zero
    (((profile_charge ψ t).trans charge).trans_ne one_ne_zero)
  have v := (hopf_dipole_overlap hq hg eq hψ zero hi).2
  let z := integratedOverlap ψ t
  have k : ‖z‖ ≤ 1 := (integratedOverlap_bound (charge.trans_ne one_ne_zero)).trans_eq charge
  have b : |Real.sign g| = 1 := by
    rcases hg.lt_or_gt with p|p
    · simp [Real.sign_of_neg p]
    simp [Real.sign_of_pos p]
  dsimp only
  rw [v, abs_mul, abs_neg, b, one_mul]
  refine ⟨(Complex.abs_re_le_norm z).trans k, ?_⟩
  constructor
  · intro e
    change |z.re| = 1 at e
    have u := pow_le_pow_left₀ (norm_nonneg _) k 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at u
    have a : z.re ^ 2 = 1 := by rw [← sq_abs, e, one_pow]
    have d : z.im = 0 := by nlinarith
    have h : z = 1 ∨ z = -1 := by
      rcases sq_eq_one_iff.mp a with p|p
      · exact .inl (Complex.ext p d)
      right
      apply Complex.ext <;> simp [p, d]
    have w : ‖z‖ = 1 := by rcases h with p|p <;> simp [p]
    exact ⟨z,h,(integratedOverlap_eq_iff hψ.continuous charge w).mp rfl⟩
  rintro ⟨c,p,r⟩
  have l : ‖c‖ = 1 := by rcases p with a|a <;> simp [a]
  rw [(integratedOverlap_eq_iff hψ.continuous charge l).mpr r]
  rcases p with a|a <;> simp [a]

/-- Exact time trace of the axial dipole with no ansatz for either
sector. Time-independent density here follows from the equation. -/
theorem hopf_dipole_time (hq : q ≠ 0) (hg : g ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : ∀ s, chargeAt ψ s = 1) (t : ℝ) :
    (∫ y, dipoleDensity ψ t y) = -Real.sign g *
      (Complex.exp (↑(2*m*t) * Complex.I) * integratedOverlap ψ 0).re := by
  have hi := Integrable.of_integral_ne_zero
    (((profile_charge ψ t).trans (charge t)).trans_ne one_ne_zero)
  have p (x) : kineticColumn q (hopfPotential q g) ψ 0 x =
      m • CorrelationCircle.B.mulVec (ψ x) := by
    have k := zero x
    rwa [spatialAction_time eq (hψ.differentiable (by decide)), sub_eq_zero] at k
  rw [(hopf_dipole_overlap hq hg eq hψ (fun _ => zero _) hi).2,
    integratedOverlap_time (hψ.of_le (by decide)) p t]

end Zitter.SelfField
