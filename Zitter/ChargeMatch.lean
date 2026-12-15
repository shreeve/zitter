/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PowerLock

/-!
# When unit charge leaves equal intensity on a torus

For two exponents in the same degree the weight ratio fixes
one positive modulus. On that torus the two powers have equal
charge cost at the same local amplitude. A third common power
therefore makes a normalized pair in two different ways.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology Real

open Polynomial CorrelationCircle
private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {k n i j : ℕ} {x : Spacetime} {q m ω t : ℝ} {c d z u v : ℂ}

variable {a b : ℕ} {r : ℝ}

/-- For i < j one modulus makes the single-power charges agree. -/
theorem ringWeight_eq_iff (hij : i < j) (hj : j ≤ k) (hz : z ≠ 0) :
    ringWeight k i z = ringWeight k j z ↔
      (‖z‖ ^ 2) ^ (j-i) = monomialWeight (k-j) j / monomialWeight (k-i) i := by
  have a := monomialWeight_pos (k-i) i
  have b : 0 < (‖z‖ ^ 2) ^ i := by positivity
  rw [ringWeight,ringWeight,ite_eq_left (hij.le.trans hj),ite_eq_left hj,
    div_eq_div_iff b.ne' (by positivity),eq_div_iff a.ne']
  conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel hij.le,pow_add]
  rw [← mul_assoc,mul_left_inj' b.ne',mul_comm]

theorem ringWeight_unique (hij : i < j) (hj : j ≤ k) :
    ∃! r : ℝ, 0 < r ∧ ringWeight k i ↑r = ringWeight k j ↑r := by
  let R := monomialWeight (k-j) j / monomialWeight (k-i) i
  have p : 0 < R := div_pos (monomialWeight_pos _ _) (monomialWeight_pos _ _)
  have n : j-i ≠ 0 := Nat.sub_ne_zero_of_lt hij
  let r := √(R ^ ((j-i : ℕ) : ℝ)⁻¹)
  have h : 0 < r := by unfold r; positivity
  have e : (r ^ 2) ^ (j-i) = R := by
    rw [show r^2 = R ^ ((j-i : ℕ) : ℝ)⁻¹ from sq_sqrt (by positivity)]
    exact Real.rpow_inv_natCast_pow p.le n
  have b (s : ℝ) (hs : 0 < s) :
      ringWeight k i ↑s = ringWeight k j ↑s ↔ (s^2)^(j-i) = R := by
    rw [ringWeight_eq_iff hij hj (Complex.ofReal_ne_zero.mpr hs.ne'),
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine ⟨r,⟨h,(b r h).mpr e⟩,?_⟩
  rintro s ⟨hs,w⟩
  have q := ((b s hs).mp w).trans e.symm
  have y := (pow_left_inj₀ (sq_nonneg s) (sq_nonneg r) n).mp q
  exact (sq_eq_sq₀ hs.le h.le).mp y

/-- With the normalization held fixed, matching density at one
point of this torus is equivalent to equality of the two sums of weights. -/
theorem ringPowerWave_match_iff (hi : i ≤ k) (hj : j ≤ k) (ha : a ≤ k) (hb : b ≤ k)
    (hz : z ≠ 0) (hu : hopfU x ≠ 0) (e : ‖hopfRatio x‖ = ‖z‖)
    {M : ℝ} (p : chargeAt (ringPowerWave k i j z c m) t = 1)
    (p' : chargeAt (ringPowerWave k a b z d M) t = 1) :
    waveCurrent (ringPowerWave k i j z c m x) 0 = waveCurrent (ringPowerWave k a b z d M x) 0 ↔
      ringWeight k i z + ringWeight k j z = ringWeight k a z + ringWeight k b z := by
  rw [ringPowerWave_charge hi hj] at p
  rw [ringPowerWave_charge ha hb] at p'
  have h := (ringWeight_pos hi hz).trans_le (le_add_of_nonneg_right (ringWeight_pos hj hz).le)
  have hc : ‖c‖^2 ≠ 0 := left_ne_zero_of_mul (p.trans_ne one_ne_zero)
  rw [ringPowerWave_density hi hj hz hu e,ringPowerWave_density ha hb hz hu e,
    mul_left_inj' (pow_ne_zero _ (inv_ne_zero (lossDen_pos x).ne')),mul_right_inj' two_ne_zero,
    norm_mul,norm_mul,mul_pow,mul_pow,mul_left_inj'
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (pow_ne_zero k hu)))]
  constructor
  · intro q
    rw [← q] at p'
    exact mul_left_cancel₀ hc (p.trans p'.symm)
  intro q
  rw [← q] at p'
  exact mul_right_cancel₀ h.ne' (p.trans p'.symm)

theorem ringWeight_seven (hz : z ≠ 0) :
    (ringWeight 2 1 z = ringWeight 2 2 z ↔ ‖z‖^2 = 4) ∧
    (ringWeight 2 0 z = ringWeight 2 1 z ↔ ‖z‖^2 = 2/3) := by
  obtain ⟨a,b,c,_⟩ := monomialWeight_quadratic
  rw [ringWeight_eq_iff (by decide : 1 < 2) le_rfl hz,
    ringWeight_eq_iff (by decide : 0 < 1) (by decide : 1 ≤ 2) hz]
  norm_num only [Nat.reduceSub,pow_one,a,b,c]
  have p := pi_pos
  constructor <;> field_simp <;> constructor <;> intro e <;> linarith

end Zitter.SelfField
