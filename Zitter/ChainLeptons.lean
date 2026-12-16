/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainFifth
import Zitter.ChainTurn

/-!
# Finite-order bound for the three charged leptons

Use the same CODATA 2022 electron-to-muon and electron-to-tau mass ratio
intervals as in LeptonPrediction. The sum over species is taken before
raising to the fifth power, so no mixed chain is discarded.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable {u v t d : ℝ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hv : v ∈ Icc (0.000287566 : ℝ) 0.000287604)

private theorem muon_sq (h : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181) :
    u^2 ∈ Icc (0.00000001 : ℝ) 0.0000234 := by
  constructor <;> nlinarith [h.1, h.2]

private theorem tau_sq (h : v ∈ Icc (0.000287566 : ℝ) 0.000287604) :
    v^2 ∈ Icc (0.00000001 : ℝ) 0.000000084 := by
  constructor <;> nlinarith [h.1, h.2]

/-- One electron, one muon and one tau. Inputs are mass ratios, not squared ratios. -/
def leptons (hμ : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : v ∈ Icc (0.000287566 : ℝ) 0.000287604) : Species where
  count := 3
  nonempty := by decide
  d := ![1, u^2, v^2]
  bounds := by
    have a := muon_sq hμ
    have b := tau_sq hτ
    intro i
    fin_cases i
    · exact ⟨one_pos, le_rfl⟩
    · change u^2 ∈ Ioc (0 : ℝ) 1
      constructor <;> linarith [a.1,a.2]
    change v^2 ∈ Ioc (0 : ℝ) 1
    constructor <;> linarith [b.1,b.2]

theorem lepton_floor (i : Fin (leptons hu hv).count) :
    0.00000001 ≤ (leptons hu hv).d i := by
  change Fin 3 at i
  change 0.00000001 ≤ (![1, u^2, v^2] : Fin 3 → ℝ) i
  fin_cases i
  · norm_num
  · exact (muon_sq hu).1
  exact (tau_sq hv).1

/-- The low-momentum bound for a heavy species, extended over the whole path. -/
theorem small_mass_ratio (hd : d ∈ Ioc (0 : ℝ) 1) (ht : 0 < t) :
    vpLog (d * transfer (param t)) ≤ d/4 * exp t := by
  have h := param_range ht
  have q := mul_pos hd.1 (transfer_pos h)
  have p : transfer (param t) ≤ exp t := by
    have e : 1-param t = exp (-t) := by unfold param; ring
    rw [transfer, e, exp_neg, div_inv_eq_mul]
    exact mul_le_of_le_one_left (exp_pos t).le (pow_le_one₀ h.1.le h.2.le)
  have a : Continuous (fun y => 6 * vpPair y) := by fun_prop
  have b : (∫ y in (0 : ℝ)..1, 6 * vpPair y * (d/4 * exp t)) = d/4 * exp t := by
    rw [intervalIntegral.integral_mul_const, vp_normalization, one_mul]
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one
    (vp_integrable q.le).1 ((a.mul continuous_const).intervalIntegrable _ _) ?_) (le_of_eq b)
  intro y hy
  have j := (vpPair_range hy).1
  have w : vpPair y ≤ 1/4 := by unfold vpPair; nlinarith [sq_nonneg (y-1/2)]
  have l := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg q.le j))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) j)
  linarith [mul_le_mul (mul_le_mul_of_nonneg_left p hd.1.le) w j (mul_pos hd.1 (exp_pos t)).le]

private theorem increase {a b k c : ℝ} (ht : 0 < t) (ha : a ∈ Icc 0 (k * t))
    (hb : b ∈ Icc 0 t) (h : b ≤ c * exp t) :
    (a+b)^5 - a^5 ≤ c * exp t * (((k+1)^5-k^5)*t^4) := by
  have l := ha.1
  have m := hb.1
  have e := ha.2
  have z : 0 ≤ k := nonneg_of_mul_nonneg_left (l.trans e) ht
  have f := hb.2
  have p : 0 ≤ c * exp t := m.trans h
  calc
    _ = b * (5*a^4 + 10*a^3*b + 10*a^2*b^2 + 5*a*b^3 + b^4) := by ring
    _ ≤ c * exp t * (5*(k*t)^4 + 10*(k*t)^3*t + 10*(k*t)^2*t^2 + 5*(k*t)*t^3 + t^4) := by
      gcongr
    _ = _ := by ring

include hu hv in
private theorem summed (ht : 0 < t) :
    let E := curve electron t
    let U := vpLog (u^2 * transfer (param t))
    let V := vpLog (v^2 * transfer (param t))
    (E+U+V)^5 - E^5 ≤ 0.000186 * exp t * t^4 := by
  have a := muon_sq hu
  have b := tau_sq hv
  have m : u^2 ∈ Ioc (0 : ℝ) 1 := by constructor <;> linarith [a.1,a.2]
  have p : v^2 ∈ Ioc (0 : ℝ) 1 := by constructor <;> linarith [b.1,b.2]
  have e : curve electron t ∈ Icc 0 t := (mean_bounds electron ht).1
  have f := (profile_bounds m ht).1
  have g := (profile_bounds p ht).1
  have h := increase (k := 1) ht (by rw [one_mul]; exact e) f
    ((small_mass_ratio m ht).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right a.2 (by norm_num : (0:ℝ) ≤ 4)) (exp_pos t).le))
  have j : curve electron t + vpLog (u^2 * transfer (param t)) ∈ Icc 0 (2*t) :=
    ⟨add_nonneg e.1 f.1, by linarith [e.2, f.2]⟩
  have y := increase ht j g
    ((small_mass_ratio p ht).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right b.2 (by norm_num : (0:ℝ) ≤ 4)) (exp_pos t).le))
  dsimp only
  linarith only [h, y, show 0 ≤ exp t * t^4 by positivity]

theorem lepton_curve (t : ℝ) :
    3 * curve (leptons hu hv) t =
      curve electron t + vpLog (u^2 * transfer (param t)) + vpLog (v^2 * transfer (param t)) := by
  have e : curve electron t = vpLog (transfer (param t)) := by
    change (∑ _i : Fin 1, vpLog (1 * transfer (param t))) / (↑(1:ℕ) : ℝ) = _
    simp
  rw [e]
  change 3 * ((∑ i : Fin 3, vpLog ((![1, u^2, v^2] : Fin 3 → ℝ) i * transfer (param t))) /
    (↑(3:ℕ) : ℝ)) = _
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (![1, u^2, v^2] : Fin 3 → ℝ) 2 = v^2 by rfl, one_mul, Nat.cast_ofNat]
  ring

/-- Unnormalized fifth moment including all 3^5 ordered choices of leptons. -/
theorem fifth_leptons :
    3^5 * moment (leptons hu hv) 5 ∈ Ioo (0.0788 : ℝ) 0.0916 := by
  have i := (moment_int (leptons hu hv) 5).const_mul ((3:ℝ)^5)
  have j := moment_int electron 5
  have f := (gamma_int (by norm_num : (0 : ℝ) < 1) 4).const_mul (0.000186:ℝ)
  rw [moment, ← integral_const_mul]
  constructor
  · refine fifth_electron.1.trans_le (setIntegral_mono_on j i measurableSet_Ioi ?_)
    intro t ht
    rw [← mul_assoc, ← mul_pow, lepton_curve]
    have a := (profile_bounds ((leptons hu hv).bounds ⟨1, by change 1 < 3; decide⟩) ht).1.1
    have b := (profile_bounds ((leptons hu hv).bounds ⟨2, by change 2 < 3; decide⟩) ht).1.1
    have m : StrictMono (fun x : ℝ => x^5) := (by decide : Odd 5).strictMono_pow
    refine mul_le_mul_of_nonneg_right (m.monotone ?_) (exp_pos _).le
    exact le_trans (le_add_of_nonneg_right a) (le_add_of_nonneg_right b)
  refine lt_of_le_of_lt (setIntegral_mono_on i (j.add f) measurableSet_Ioi ?_) ?_
  · intro t ht
    simp only [Pi.add_apply]
    rw [← mul_assoc, ← mul_pow, lepton_curve,
      show exp (-1*t) = exp t * exp (-2*t) by rw [← exp_add]; ring_nf]
    have m := summed hu hv ht
    dsimp only at m
    linarith only [mul_le_mul_of_nonneg_right m (exp_pos (-2*t)).le]
  rw [integral_add' j f, integral_const_mul, gamma_area (by norm_num : (0 : ℝ) < 1)]
  have h := fifth_electron.2
  unfold moment at h
  norm_num [Nat.factorial] at h ⊢
  linarith

end Zitter.BubbleChain
