/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ThreeTimes

/-!
# Exact aliases and arbitrary finite precision

An evenly spaced sampling grid has exact aliases even for the
whole four-current. For any finite schedule there are arbitrarily
large masses whose phases approximate the given ones simultaneously.
This is just compactness of a finite product of circles.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {a b c d : ℂ}

theorem uniform_grid_current {τ : ℝ} (hτ : 0 < τ)
    (m : ℝ) (a b c d : ℂ) (j : ℤ) (y : Space) :
    waveCurrent (hopfMix (m + π/τ) a b c d (slice (j*τ) y)) =
      waveCurrent (hopfMix m a b c d (slice (j*τ) y)) := by
  have z : (↑(2 * (m + π/τ) * ((j:ℝ)*τ)) : ℂ) * Complex.I =
      ↑(2*m*((j:ℝ)*τ)) * Complex.I + j * (2 * π * Complex.I) := by
    rw [show 2 * (m + π/τ) * ((j:ℝ)*τ) = 2*m*((j:ℝ)*τ) + j*(2*π) by field_simp]
    push_cast
    ring
  have e : Complex.exp (↑(2 * (m + π/τ) * ((j:ℝ)*τ)) * Complex.I) =
      Complex.exp (↑(2*m*((j:ℝ)*τ)) * Complex.I) := by
    rw [z, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hopfMix_apply, hopfMix_apply]
  funext i
  cases i using Fin.cases with
  | zero => rw [loss_density, loss_density]
  | succ i =>
    rw [loss_current, loss_current, show slice (j*τ) y 0 = j*τ by rfl, e]

theorem uniform_grid_alias {τ : ℝ} (hτ : 0 < τ) (m : ℝ) (a b c d : ℂ) :
    ∃ n > m, ∀ (j : ℤ) (y : Space),
      waveCurrent (hopfMix n a b c d (slice (j*τ) y)) =
        waveCurrent (hopfMix m a b c d (slice (j*τ) y)) :=
  ⟨m + π/τ, lt_add_of_pos_right _ (by positivity), uniform_grid_current hτ _ _ _ _ _⟩

private theorem phase_shift (m p q t : ℝ) :
    ‖Complex.exp (↑(2*(m+p-q)*t) * Complex.I) - Complex.exp (↑(2*m*t) * Complex.I)‖ =
    ‖Complex.exp (↑(2*p*t) * Complex.I) - Complex.exp (↑(2*q*t) * Complex.I)‖ := by
  let z := fun r : ℝ => Complex.exp (↑(2*r*t) * Complex.I)
  have e (r s : ℝ) : z (r + s) = z r * z s := by
    unfold z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change ‖z (m+p-q) - z m‖ = ‖z p - z q‖
  have a : z (m+p-q) = z p * z (m-q) := by rw [← e]; congr 1; ring
  have b : z m = z q * z (m-q) := by rw [← e]; congr 1; ring
  rw [a, b, ← sub_mul, norm_mul, show ‖z (m-q)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
    mul_one]

theorem finite_phase_alias {ι : Type} [Finite ι] (T : ι → ℝ)
    (m L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n > m + L, ∀ i, ‖Complex.exp (↑(2 * n * T i) * Complex.I) -
      Complex.exp (↑(2 * m * T i) * Complex.I)‖ < ε := by
  let := Fintype.ofFinite ι
  let f : ℕ → ι → ℂ := fun n i => Complex.exp (↑(2*(n:ℝ)*T i) * Complex.I)
  have p (n : ℕ) : f n ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (Complex.norm_exp_ofReal_mul_I _).le
  obtain ⟨_,_,φ,hφ,ht⟩ := (isCompact_closedBall 0 1).tendsto_subseq p
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (L + φ N)
  have hp : L + φ N < φ (N+K) :=
    hK.trans_le (Nat.cast_le.mpr ((Nat.le_add_left K N).trans (hφ.id_le _)))
  refine ⟨m + φ (N+K) - φ N, by linarith, fun i => ?_⟩
  rw [phase_shift]
  have k := (dist_le_pi_dist (f (φ (N+K))) (f (φ N)) i).trans_lt
    (hN (N+K) (Nat.le_add_right _ _) N le_rfl)
  rw [dist_eq_norm] at k
  exact k


theorem unitary_contrast (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ) (x : Spacetime) :
    ‖2 * star (hopfLinear a b x) * hopfLinear c d x‖ ≤ 1 := by
  have k : ‖hopfLinear a b x‖ ^ 2 + ‖hopfLinear c d x‖ ^ 2 = 1 := by
    rw [hopfLinear, hopfLinear, unitary_preserves_pair h, hopf_coordinates]
  rw [norm_mul, norm_mul, norm_star, Complex.norm_ofNat]
  nlinarith [sq_nonneg (‖hopfLinear a b x‖ - ‖hopfLinear c d x‖)]

/-- No matter how many exact sampling times are fixed in advance,
positive error tolerance allows a distant candidate even when one
observes the signed velocity at every spatial point at those times. -/
theorem finite_speed_alias (h : !![a, b; c, d] ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {ι : Type} [Finite ι] (T : ι → ℝ) (m L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n > m + L, ∀ (i : ι) (y : Space), let x := slice (T i) y
      |hopfSpeed (hopfMix n a b c d x) x - hopfSpeed (hopfMix m a b c d x) x| < ε := by
  obtain ⟨n,hn,e⟩ := finite_phase_alias T m L hε
  refine ⟨n,hn,fun i y => ?_⟩
  dsimp only
  rw [unitary_speed h, unitary_speed h, neg_sub_neg, abs_sub_comm,
    ← Complex.sub_re, ← sub_mul, show slice (T i) y 0 = T i by rfl]
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (unitary_contrast h _)).trans_lt (e i)

end Zitter.SelfField
