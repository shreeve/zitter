/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PositiveRing

/-!
# Energy integration and local observables on the prescribed ring

Use units ħ = c = 1 and the commuting free canonical tensor. The energy
spectral weight for E = E₀ + u is u exp(−u) for u > 0. At a fixed azimuth
each angular shell has the same spinor trace, leaving one scalar integral.
-/

noncomputable section
namespace Zitter.PositiveRing
open MeasureTheory Set Filter Real CorrelationCircle
open scoped Topology

/-- Energy envelope in units where the exponential decay scale is one. -/
def envelope (E t : ℝ) : ℂ := Complex.exp (-Complex.I * E * t) / (1 + Complex.I * t)^2

private theorem nz (t : ℝ) : (1 + Complex.I * t : ℂ) ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

/-- Exact Fourier integral of the positive half-line weight. The minimum
energy E is chosen above the mass in the three-dimensional construction. -/
theorem spectrum (E t : ℝ) :
    (∫ u : ℝ in Ioi 0, (u : ℂ) * Complex.exp (-↑u - Complex.I * (↑E + ↑u) * ↑t)) =
      envelope E t := by
  let a : ℂ := 1 + Complex.I * t
  have ha : a ≠ 0 := nz t
  let F (u : ℝ) := -(↑u * Complex.exp (-a * u) / a + Complex.exp (-a * u) / a^2)
  have d (u : ℝ) : HasDerivAt F (↑u * Complex.exp (-a * u)) u := by
    have l := (hasDerivAt_id' u).ofReal_comp
    have e := (l.const_mul (-a)).cexp
    convert (((l.mul e).div_const a).add (e.div_const (a^2))).neg using 1
    simp only [Complex.ofReal_one]
    field_simp
    ring
  have n (u : ℝ) : ‖Complex.exp (-a * u)‖ = exp (-u) := by
    simp [Complex.norm_exp, a]
  have hi : IntegrableOn (fun u : ℝ => (u : ℂ) * Complex.exp (-a * u)) (Ioi 0) := by
    apply (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))).mp
    have h : IntegrableOn (fun u : ℝ => u * exp (-u)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
        (by norm_num : (-1:ℝ) < 1) (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1)
    apply h.congr_fun _ measurableSet_Ioi
    intro u hu
    simp [n, -neg_mul, abs_of_pos (mem_Ioi.mp hu)]
  have lim (k : ℕ) :
      Tendsto (fun u : ℝ => (u : ℂ)^k * Complex.exp (-a * u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    simp [n, -neg_mul, abs_of_pos hu]
  have hf : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (((lim 1).div_const a).add ((lim 0).div_const (a^2))).neg
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => d u) hi hf
  have fac (u : ℝ) :
      (u : ℂ) * Complex.exp (-↑u - Complex.I * (↑E + ↑u) * ↑t) =
        Complex.exp (-Complex.I * E * t) * (↑u * Complex.exp (-a * u)) := by
    rw [mul_left_comm, ← Complex.exp_add]
    unfold a
    congr 2
    ring
  simp_rw [fac]
  rw [integral_const_mul, eq]
  simp [F, a, envelope, div_eq_mul_inv]


/-- Spinor at azimuth φ on the selected circle, with scalar amplitude a. -/
def tangent (φ : ℝ) (a : ℂ) : Fin 4 → ℂ :=
  ![a, 0, 0, (↑(sin φ) - Complex.I * ↑(cos φ)) * a]

private theorem tangent_flux (φ : ℝ) (a b : ℂ) :
    flux (tangent φ a) (tangent φ b) =
      (2 * (star a * b).re) • zitterVel 1 φ := by
  have h := sin_sq_add_cos_sq φ
  funext i
  fin_cases i <;> simp [flux, tangent, zitterVel, A, standardCoeffs, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im,
    -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring_nf
  linear_combination (a.re*b.re + a.im*b.im) * h

/-- Any nonzero envelope gives a nonzero null current in the tangent direction. -/
theorem tangent_current (φ : ℝ) (a : ℂ) :
    waveCurrent (tangent φ a) = (2 * ‖a‖^2) • zitterVel 1 φ := by
  change flux (tangent φ a) (tangent φ a) = _
  rw [tangent_flux]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]

/-- The signal never vanishes at finite time. Its squared amplitude decays. -/
theorem envelope_power (E t : ℝ) : ‖envelope E t‖ ^ 2 = 1 / (1+t^2)^2 := by
  simp only [envelope, norm_div, norm_pow, div_pow, Complex.norm_exp]
  have h : ‖(1 : ℂ) + Complex.I * t‖ ^ 2 = 1 + t^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, sq]
  simp [Complex.mul_re, Complex.mul_im, h]

private theorem derivative (E t : ℝ) :
    HasDerivAt (envelope E)
      ((-Complex.I * (↑E + 2 / (1 + Complex.I*t))) * envelope E t) t := by
  have h := (hasDerivAt_id' t).ofReal_comp
  have a := (h.const_mul (-Complex.I * E)).cexp
  have b := ((h.const_mul Complex.I).const_add 1).pow 2
  have hn := nz t
  convert a.div b (pow_ne_zero 2 hn) using 1 <;> try rfl
  simp only [envelope, Pi.pow_apply, Complex.ofReal_one]
  field_simp
  ring

/-- Positive local energy density for the canonical time column. The derivative
is a partial time derivative at fixed azimuth, not one following the current. -/
theorem ring_energy {E : ℝ} (hE : 0 < E) (φ t : ℝ) :
    let ψ := fun s => tangent φ (envelope E s)
    ∃ d, HasDerivAt ψ d t ∧
      flux (ψ t) (Complex.I • d) = (E + 2 / (1+t^2)) • waveCurrent (ψ t) ∧
      0 < flux (ψ t) (Complex.I • d) 0 := by
  let k : ℂ := ↑E + 2 / (1 + Complex.I*t)
  let a := envelope E t
  let b := -Complex.I * k * a
  have hd : HasDerivAt (fun s => tangent φ (envelope E s)) (tangent φ b) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact derivative E t
    · exact hasDerivAt_const t (0 : ℂ)
    · exact hasDerivAt_const t (0 : ℂ)
    · exact (derivative E t).const_mul _
  have eq : Complex.I • tangent φ b = tangent φ (k*a) := by
    have c : Complex.I * b = k*a := by
      rw [show b = -Complex.I * k * a from rfl, ← mul_assoc, ← mul_assoc,
        mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    funext i
    fin_cases i <;> simp [tangent, c, mul_left_comm Complex.I]
  have r : k.re = E + 2 / (1+t^2) := by
    simp [k, Complex.div_re, Complex.normSq_apply, sq]
  have h : flux (tangent φ a) (Complex.I • tangent φ b) =
      (E + 2 / (1+t^2)) • waveCurrent (tangent φ a) := by
    rw [eq, tangent_flux, tangent_current, smul_smul, ← r]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    congr 1
    ring
  refine ⟨_, hd, h, ?_⟩
  change 0 < flux (tangent φ a) (Complex.I • tangent φ b) 0
  rw [h, tangent_current, show a = envelope E t from rfl, envelope_power]
  simp only [Pi.smul_apply, zitterVel, Matrix.cons_val_zero, smul_eq_mul]
  positivity


/-- Shell integral on the ring after the azimuth and parity reductions.
s = pR and L = (E+m)R, so the lower-component factor p/(E+m) is s/L. -/
def shellTrace (s L φ : ℝ) : Fin 4 → ℂ :=
  let w := weight (coeffA s L) (coeffB s L)
  let U := ∫ u in (0:ℝ)..1, w u * cos (s*u)
  let V := ∫ u in (0:ℝ)..1, u * w u * sin (s*u)
  ![↑U, 0, 0, (↑(sin φ) - Complex.I * ↑(cos φ)) * ↑(s*V/L)]

private theorem shell_eq {s L : ℝ} (hs : 2 ≤ s) (hL : 0 < L) (φ : ℝ) :
    shellTrace s L φ = tangent φ 1 := by
  obtain ⟨a, b⟩ := match_ring hs L
  simp only [shellTrace, a, b, div_self hL.ne', Complex.ofReal_one, tangent]

/-- Energy integral of the angularly reduced field on the circle. E is the
lower edge of the spectrum and u the energy above it. -/
def ringPacket (m R E φ t : ℝ) (i : Fin 4) : ℂ :=
  ∫ u : ℝ in Ioi 0, (↑u * Complex.exp (-↑u - Complex.I * (↑E + ↑u) * ↑t)) *
    shellTrace (R * √((E+u)^2-m^2)) (R * (E+u+m)) φ i

/-- The reduced field on a ring of any positive radius, for a spectrum
starting at E with p(E)R ≥ 2. The common overall normalization is omitted. -/
theorem packet_trace {m R E : ℝ} (hm : 0 < m) (hR : 0 < R) (hE : 0 < E)
    (h : 2 ≤ R * √(E ^ 2 - m ^ 2)) (φ t : ℝ) :
    ringPacket m R E φ t = tangent φ (envelope E t) := by
  funext i
  unfold ringPacket
  calc
    _ = ∫ u : ℝ in Ioi 0, (↑u * Complex.exp (-↑u - Complex.I * (↑E + ↑u) * ↑t)) *
        tangent φ 1 i := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hp : 0 < u := hu
      have hs : 2 ≤ R * √((E+u)^2-m^2) := h.trans
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by nlinarith)) hR.le)
      simp only [shell_eq hs (by positivity : 0 < R * (E+u+m)) φ]
    _ = _ := by
      rw [integral_mul_const, spectrum]
      fin_cases i <;> simp [tangent, mul_comm]

/-- A lightlike circular streamline with strictly positive energy density.
The angular velocity is 1/R. The flux derivative holds the spatial angle fixed.
Select R = 1/(2m) for the zitter radius. -/
theorem packet_helix {m R E : ℝ} (hm : 0 < m) (hR : 0 < R) (hE : 0 < E)
    (h : 2 ≤ R * √(E ^ 2 - m ^ 2)) (t : ℝ) :
    let ψ := ringPacket m R E (R⁻¹ * t)
    HasDerivAt (zitterPos R⁻¹) (((1 + t^2)^2 / 2) • waveCurrent (ψ t)) t ∧
      Q (waveCurrent (ψ t)) = 0 ∧
      ∃ d, HasDerivAt ψ d t ∧ 0 < flux (ψ t) (Complex.I • d) 0 := by
  dsimp only
  rw [show ringPacket m R E (R⁻¹ * t) =
      (fun s => tangent (R⁻¹ * t) (envelope E s)) from funext (packet_trace hm hR hE h _)]
  obtain ⟨d, hd, _, hp⟩ := ring_energy hE (R⁻¹*t) t
  refine ⟨?_, ?_, d, hd, hp⟩
  · rw [tangent_current, envelope_power, smul_smul,
      show (1+t^2)^2 / 2 * (2 * (1 / (1+t^2)^2)) = 1 by field_simp, one_smul]
    simpa only [zitterVel, one_mul] using hasDerivAt_zitterPos (inv_ne_zero hR.ne') t
  · rw [tangent_current, QuadraticMap.map_smul, Q_zitterVel, smul_zero]

/-- The cutoff can be chosen explicitly for every positive radius, with no
equation selecting R. At R = 1/(2m) it is √17 m. -/
theorem cutoff {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    let E := √(m^2 + (2/R)^2)
    0 < E ∧ R * √(E^2 - m^2) = 2 := by
  dsimp only
  constructor
  · positivity
  · rw [sq_sqrt (by positivity), add_sub_cancel_left, sqrt_sq (by positivity)]
    field_simp

/-- The tangent construction also distinguishes a vanishing signal. -/
theorem tangent_zero_iff (φ : ℝ) (a : ℂ) :
    waveCurrent (tangent φ a) = 0 ↔ a = 0 := by
  rw [tangent_current]
  have nzv : zitterVel 1 φ ≠ 0 := by
    intro h
    simpa [zitterVel] using congrFun h 0
  simp [smul_eq_zero, nzv]

end Zitter.PositiveRing
