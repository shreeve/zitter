/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PairRank

/-!
# A round shell permits just two field strengths

No assumption on time evolution or total-charge normalization
is needed. The field strength is dimensionless. The result
therefore selects neither a mass nor a length.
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

theorem hopfSection_round
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P) (k : ℕ) (z : ℂ) :
    ‖hopfSection ψ 0 k t z‖ ^ 2 + ‖hopfSection ψ 2 k t z‖ ^ 2 =
      4 * P * (1 + ‖z‖ ^ 2) ^ k := by
  have ht := hopfChart_time t z
  have e := hopfScalar_density (hopf_aligned_at hq hg hψ zero hi ht)
  rw [hopf_shell_density hq hg.ne' hψ zero hi shell ht, inv_pow, mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero 2 (lossDen_pos _).ne'), mul_one] at e
  rw [hopfSection_norm, hopfSection_norm, mul_pow, mul_pow (‖hopfScalar ψ 2 _‖),
    ← add_mul, e, ← pow_mul, mul_comm k 2, pow_mul, sq_sqrt (by positivity)]

theorem hopf_round_degree
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (charge : chargeAt ψ t ≠ 0)
    (weight : g = 3 + 2 * k) (round : RadialDensity ψ t) : k = 0 ∨ k = 1 := by
  have hi := Integrable.of_integral_ne_zero ((profile_charge ψ t).trans_ne charge)
  obtain ⟨P,h⟩ := (radial_shell_iff hq hg.ne' hψ zero hi).mp round
  have e : 4 * P ≠ 0 := by
    intro a
    exact charge ((hopf_shell_charge hq hg.ne' hψ zero hi h).trans (by rw [a, zero_mul]))
  obtain ⟨p,_,a⟩ := hopfSection_polynomial hq hg hψ zero hi weight (.inl rfl)
  obtain ⟨r,_,b⟩ := hopfSection_polynomial hq hg hψ zero hi weight (.inr rfl)
  apply polynomial_pair_degree (p := p) (p' := r) (Complex.ofReal_ne_zero.mpr e)
  intro z
  have d := hopfSection_round hq hg hψ zero hi h k z
  rw [a,b] at d
  rw [← complex_sq_eq, ← complex_sq_eq, ← complex_sq_eq, ← Complex.ofReal_add,
    d, Complex.ofReal_mul (4*P), Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]

theorem flip_radial (h : RadialDensity ψ t) :
    RadialDensity (fun x => sectorFlip (ψ x)) t := by
  intro x w hx hw k
  rw [flip_density, flip_density, h x w hx hw k]

theorem hopf_round_amplitude (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (charge : chargeAt ψ t ≠ 0) (round : RadialDensity ψ t) :
    q ≠ 0 ∧ (|g| = 3 ∨ |g| = 5) := by
  obtain ⟨hq,k,h⟩ := hopf_amplitude hψ zero charge
  have a : 0 < |g| := by rw [h]; positivity
  have b : k = 0 ∨ k = 1 := by
    rcases (abs_pos.mp a).lt_or_gt with p | p
    · rw [abs_of_neg p] at h
      exact hopf_round_degree (neg_ne_zero.mpr hq) (neg_pos.mpr p) (flip_smooth hψ)
        (hopf_flip_zero hψ zero) ((flip_charge ψ t).trans_ne charge) h (flip_radial round)
    rw [abs_of_pos p] at h
    exact hopf_round_degree hq p hψ zero charge h round
  refine ⟨hq,?_⟩
  rcases b with rfl|rfl <;> rw [h] <;> norm_num

end Zitter.SelfField
