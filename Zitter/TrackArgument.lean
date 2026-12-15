/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FlashClock

/-!
# Instantaneous and global obstructions

At every point a null track must move fast enough to accommodate
the two phase rates. If its speed is smaller than m everywhere,
the real part of the second coordinate stays strictly positive.
The larger term in that coordinate then has a bounded continuous
argument, which gives a second obstruction over long intervals.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

variable {γ : ℝ → Spacetime} {m s : ℝ} {a b c d u v z : ℂ} {U : ℝ → ℂ}

theorem unitary_track_instant (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ) (s : ℝ) :
    |m| ≤ (1 + (hopfV (γ s)).re) * pathSpeed γ s := by
  obtain ⟨l,_,_,e⟩ := unitary_track_motion mix path s
  have p : 0 < 1 + (hopfV (γ s)).re := by rw [hopf_scale]; exact div_pos two_pos (lossDen_pos _)
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg p.le (show 0 ≤ pathSpeed γ s from norm_nonneg _)),
    sq_abs,mul_pow,← e]
  nlinarith [sq_nonneg (l-m)]

theorem unitary_track_side (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (slow : pathSpeed γ s < m) : 0 < (hopfV (γ s)).re := by
  by_contra! k
  have e := mul_nonpos_of_nonpos_of_nonneg k (show 0 ≤ pathSpeed γ s from norm_nonneg _)
  linarith [unitary_track_instant mix path s,le_abs_self m]

theorem major_slit (h : 0 < (u + v).re) (w : ‖v‖ ≤ ‖u‖) : u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rw [Complex.add_re] at h
  by_cases z : u.im = 0
  · left
    by_contra! k
    have a : ‖u‖ = -u.re := by
      apply (sq_eq_sq₀ (norm_nonneg _) (neg_nonneg.mpr k)).mp
      rw [Complex.sq_norm,Complex.normSq_apply,z]
      ring
    linarith [Complex.re_le_norm v]
  exact .inr z

theorem argument_deriv {l : ℝ} (p : z * U s ∈ Complex.slitPlane)
    (h : HasDerivAt U (↑l * Complex.I * U s) s) :
    HasDerivAt (fun t => (z * U t).arg) l s := by
  have a := Complex.slitPlane_ne_zero p
  have d := (Complex.hasDerivAt_log p).scomp s (h.const_mul z)
  rw [smul_eq_mul,show z * (↑l * Complex.I * U s) * (z * U s)⁻¹ = ↑l * Complex.I by
    rw [show z * (↑l * Complex.I * U s) = ↑l * Complex.I * (z * U s) by ring,
      mul_assoc,mul_inv_cancel₀ a,mul_one]] at d
  have b := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s d
  convert b using 1
  · funext t
    exact (Complex.log_im (z * U t)).symm
  change l = ((l:ℂ)*Complex.I).im
  simp

/-!
## A bounded angle for a slow null track

Of the two terms contributing to the second sphere coordinate,
use the larger in modulus throughout. Its argument never crosses
the cut. Reverse its orientation if it is the second term.
-/

private theorem dominant (k : ‖d‖ ≤ ‖b‖)
    (h : 0 < (star b * u + star d * v).re)
    (p : ‖u‖ ^ 2 = 1 / 2) (q : ‖v‖ ^ 2 = 1 / 2) :
    star b * u ∈ Complex.slitPlane := by
  apply major_slit h
  rw [norm_mul,norm_mul,norm_star,norm_star,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (q.trans p.symm)]
  exact mul_le_mul_of_nonneg_right k (norm_nonneg _)

private theorem dominant_cos (k : ‖d‖ ≤ ‖b‖)
    (h : ‖b‖ ^ 2 + ‖d‖ ^ 2 = 1) (p : ‖u‖ ^ 2 = 1 / 2) (e : b * d = 0) :
    √2 * (star b * u + star d * v).re = cos (star b * u).arg := by
  have a : d = 0 := by
    rcases mul_eq_zero.mp e with a|a
    · rw [a,norm_zero] at k
      exact norm_eq_zero.mp (le_antisymm k (norm_nonneg _))
    exact a
  rw [a,norm_zero] at h
  have c : √2 * ‖star b * u‖ = 1 := by
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),norm_mul,norm_star,mul_pow,p]
    linarith
  rw [a,star_zero,zero_mul,add_zero,← Complex.norm_mul_cos_arg (star b * u),← mul_assoc,c,one_mul]

theorem unitary_track_argument (mix : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (path : NullTrack (hopfMix m a b c d) γ)
    (slow : ∀ s, pathSpeed γ s < m) :
    ∃ A : ℝ → ℝ, (∀ s, |A s| ≤ π) ∧
      ∀ s, ∃ l : ℝ, HasDerivAt A l s ∧
        l^2/2 + (l-2*m)^2/2 = (1+(hopfV (γ s)).re)^2 * pathSpeed γ s ^ 2 ∧
        (b*d = 0 → √2 * (hopfV (γ s)).re = cos (A s)) := by
  have p s := unitary_null_values mix (path.2 s).2
  have e s := unitary_track_side mix path (slow s)
  have h := unitary_second_column mix
  rcases le_total ‖d‖ ‖b‖ with y|y
  · refine ⟨fun s => (star b * hopfLinear a b (γ s)).arg,
      fun _ => Complex.abs_arg_le_pi _,fun s => ?_⟩
    obtain ⟨l,f,_,v⟩ := unitary_track_motion mix path s
    have w := e s
    rw [unitary_inverse_v mix] at w
    refine ⟨l,argument_deriv (dominant y w (p s).1 (p s).2.1) f,v,fun z => ?_⟩
    rw [unitary_inverse_v mix]
    exact dominant_cos y h (p s).1 z
  refine ⟨fun s => -(star d * hopfLinear c d (γ s)).arg,
    fun _ => by rw [abs_neg]; exact Complex.abs_arg_le_pi _,fun s => ?_⟩
  obtain ⟨l,_,g,v⟩ := unitary_track_motion mix path s
  have w := e s
  rw [unitary_inverse_v mix,add_comm] at w
  refine ⟨-(l-2*m),(argument_deriv (U := fun t => hopfLinear c d (γ t)) (s := s)
    (dominant y w (p s).2.1 (p s).1) g).neg,?_,fun z => ?_⟩
  · linear_combination v
  rw [cos_neg,unitary_inverse_v mix,add_comm]
  rw [add_comm] at h
  rw [mul_comm] at z
  exact dominant_cos y h (p s).2.1 z

end Zitter.SelfField
