/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfAlignment

/-!
# Integrated overlap of the two rest sectors

Twice the overlap has modulus at most the number density. Equality
after integration forces both sectors to agree up to the very same
unit complex number across the entire slice. No equation is needed
for this bound.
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

/-- Complex overlap, normalized to modulus at most one on a unit slice. -/
def integratedOverlap (ψ : Spinor) (t : ℝ) : ℂ :=
  ∫ y, 2 * sectorOverlap (ψ (slice t y))

theorem overlap_bound (u : Col) : ‖2 * sectorOverlap u‖ ≤ waveCurrent u 0 := by
  rw [density_sum_sq, Fin.sum_univ_four, norm_mul, Complex.norm_ofNat, sectorOverlap]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2))
  rw [norm_mul, norm_mul, norm_star, norm_star]
  linarith [sq_nonneg (‖u 0‖ - ‖u 2‖), sq_nonneg (‖u 1‖ - ‖u 3‖)]

theorem overlap_integrable (hψ : Continuous ψ)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) :
    Integrable (fun y => 2 * sectorOverlap (ψ (slice t y))) := by
  have k := sectorOverlap_smooth.continuous.comp (hψ.comp (smooth_slice t).continuous)
  exact hi.mono' (continuous_const.mul k).aestronglyMeasurable
    (Eventually.of_forall fun _ => overlap_bound _)

theorem integratedOverlap_bound (charge : chargeAt ψ t ≠ 0) :
    ‖integratedOverlap ψ t‖ ≤ chargeAt ψ t := by
  rw [← profile_charge]
  exact norm_integral_le_of_norm_le
    (Integrable.of_integral_ne_zero ((profile_charge ψ t).trans_ne charge))
    (Eventually.of_forall fun _ => overlap_bound _)

theorem overlap_defect (u : Col) {c : ℂ} (hc : ‖c‖ = 1) :
    waveCurrent u 0 - (star c * (2 * sectorOverlap u)).re =
      ‖u 2 - c * u 0‖ ^ 2 + ‖u 3 - c * u 1‖ ^ 2 := by
  have k : c.re ^ 2 + c.im ^ 2 = 1 := by
    simpa only [sq, Complex.normSq_apply] using
      (Complex.normSq_eq_norm_sq c).trans (by rw [hc, one_pow])
  rw [density_sum_sq, Fin.sum_univ_four]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sectorOverlap, Complex.star_def,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination -((u 0).re^2 + (u 0).im^2 + (u 1).re^2 + (u 1).im^2) * k

/-- A prescribed phase c saturates the bound if and only if it
matches the two sectors at every point, including the nodes. -/
theorem integratedOverlap_eq_iff (hψ : Continuous ψ) (charge : chargeAt ψ t = 1)
    {c : ℂ} (hc : ‖c‖ = 1) :
    integratedOverlap ψ t = c ↔ ∀ y,
      let u := ψ (slice t y)
      u 2 = c * u 0 ∧ u 3 = c * u 1 := by
  let z (y : Space) := ψ (slice t y)
  let f (y : Space) := waveCurrent (z y) 0 - (star c * (2 * sectorOverlap (z y))).re
  have h : Continuous z := hψ.comp (smooth_slice t).continuous
  have cf : Continuous f := ((current_continuous 0).comp h).sub
    (Complex.continuous_re.comp (continuous_const.mul (continuous_const.mul
      (sectorOverlap_smooth.continuous.comp h))))
  have hi : Integrable (fun y => waveCurrent (z y) 0) :=
    Integrable.of_integral_ne_zero (((profile_charge ψ t).trans charge).trans_ne one_ne_zero)
  have io : Integrable (fun y => star c * (2 * sectorOverlap (z y))) :=
    (overlap_integrable hψ hi).const_mul _
  have i : Integrable f := hi.sub io.re
  have n (y) : 0 ≤ f y := by unfold f; rw [overlap_defect _ hc]; positivity
  constructor
  · intro e
    have k : (∫ y, f y) = 0 := by
      unfold f
      have b : Integrable (fun y => (star c * (2 * sectorOverlap (z y))).re) := io.re
      rw [integral_sub hi b]
      have a : (∫ y, (star c * (2 * sectorOverlap (z y))).re) =
          (star c * integratedOverlap ψ t).re := by
        change (∫ y, RCLike.re (star c * (2 * sectorOverlap (z y)))) = _
        rw [integral_re io, integral_const_mul]
        rfl
      rw [a, e, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_re]
      exact sub_eq_zero.mpr ((profile_charge ψ t).trans charge)
    have ae := (integral_eq_zero_iff_of_nonneg n i).mp k
    intro y
    have b := congrFun (Measure.eq_of_ae_eq ae cf continuous_zero) y
    change f y = 0 at b
    unfold f at b
    rw [overlap_defect _ hc] at b
    have p := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp b
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp p.1)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp p.2))⟩
  intro e
  have eq (y) : 2 * sectorOverlap (z y) = c * (waveCurrent (z y) 0 : ℂ) := by
    have b : z y 2 = c * z y 0 ∧ z y 3 = c * z y 1 := e y
    rw [density_sum_sq, Fin.sum_univ_four, sectorOverlap, b.1, b.2, norm_mul, norm_mul,
      hc, one_mul, one_mul]
    simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_add,
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  change (∫ y, 2 * sectorOverlap (z y)) = c
  simp only [eq, integral_const_mul, integral_complex_ofReal]
  rw [show (∫ y, waveCurrent (z y) 0) = 1 from (profile_charge ψ t).trans charge,
    Complex.ofReal_one, mul_one]

theorem integratedOverlap_examples :
    integratedOverlap 0 0 = 0 ∧ integratedOverlap (lossClock 0) 0 = 1 ∧
      integratedOverlap (lossClock 0) 0 ≠ 0 := by
  have b : integratedOverlap (lossClock 0) 0 = 1 := by
    apply (integratedOverlap_eq_iff (lossClock_smooth _).continuous
      (lossClock_charge 0 0) norm_one).mpr
    intro y
    simp [lossClock, lossWave, lossSeed]
  refine ⟨?_, b, b.trans_ne one_ne_zero⟩
  simp [integratedOverlap, sectorOverlap]

/-- The total complex amplitude rotates at angular frequency
2m. This identity is valid through nodes and when the amplitude
vanishes by cancellation. No derivative of a spatial integral. -/
theorem integratedOverlap_time (hψ : ContDiff ℝ 1 ψ)
    (p : ∀ x, kineticColumn q a ψ 0 x = m • CorrelationCircle.B.mulVec (ψ x)) (t : ℝ) :
    integratedOverlap ψ t =
      Complex.exp (↑(2*m*t) * Complex.I) * integratedOverlap ψ 0 := by
  let c := ↑(2*m) * Complex.I
  have h (y) : sectorOverlap (ψ (slice t y)) =
      Complex.exp (↑(2*m*t) * Complex.I) * sectorOverlap (ψ (slice 0 y)) := by
    let z (s : ℝ) := sectorOverlap (ψ (slice s y))
    let f (s : ℝ) := Complex.exp (-c * s) * z s
    have k (s : ℝ) : HasDerivAt f 0 s := by
      have d : HasDerivAt z (c * z s) s := overlap_line (q := q) (a := a) (c := 0)
        (d := m) (y := y) (t := s) (hψ.differentiable one_ne_zero)
        (by rw [zero_smul, zero_add, p])
      have e := (((hasDerivAt_id' s).ofReal_comp.const_mul (-c)).cexp).mul d
      rw [show Complex.exp (-c * (s:ℂ)) * (-c * (↑(1:ℝ))) * z s +
          Complex.exp (-c * s) * (c * z s) = 0 by push_cast; ring] at e
      exact e
    have e : f t = f 0 := is_const_of_deriv_eq_zero
      (fun s => (k s).differentiableAt) (fun s => (k s).deriv) _ _
    apply mul_left_cancel₀ (Complex.exp_ne_zero (-c * t))
    change f t = _ * (_ * z 0)
    rw [e, ← mul_assoc, ← Complex.exp_add]
    have b : -c * t + ↑(2*m*t) * Complex.I = 0 := by unfold c; push_cast; ring
    rw [b]
    simp [f]
  unfold integratedOverlap
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [h, mul_left_comm]

end Zitter.SelfField
