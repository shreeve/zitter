/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainLeptons
import Zitter.ChainStep

/-!
# A finite, certified high-order contribution

Sum only from the six-loop term through the unique least term. This is a
finite change of truncation in the standard chain prescription. It is not
an error bound for all of QED, or a bound on a putative infinite sum.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

variable {u v R : ℝ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hv : v ∈ Icc (0.000287566 : ℝ) 0.000287604)

/-- All three lepton species at six loops in the chain. -/
theorem order_six (hR : R ∈ Icc 137.035 137.037) :
    10 ^ 20 * contribution (leptons hu hv) (1/R) 5 ∈ Ioo (5.09 : ℝ) 5.93 := by
  have p : 0 < R := by linarith [hR.1]
  have c : (430.5:ℝ) ≤ π*R := by
    linarith [mul_le_mul pi_gt_d20.le hR.1 (by norm_num) pi_pos.le]
  have d : π*R ≤ 430.52 := by
    linarith [mul_le_mul pi_lt_d20.le hR.2 p.le (by norm_num)]
  have e : contribution (leptons hu hv) (1/R) 5 =
      (3^5 * moment (leptons hu hv) 5) / (3^5 * (π*R)^6) := by
    rw [contribution, show (leptons hu hv).count = 3 by rfl, Nat.cast_ofNat]
    field_simp
  rw [e, ← mul_div_assoc]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [(fifth_leptons hu hv).1, pow_le_pow_left₀ (mul_pos pi_pos p).le d 6]
  rw [div_lt_iff₀ (by positivity)]
  linarith only [(fifth_leptons hu hv).2, pow_le_pow_left₀ (by norm_num) c 6]

theorem lepton_step (hR : R ∈ Icc 137.035 137.037) (n : ℕ) :
    let f := contribution (leptons hu hv) (1/R)
    f (n+1) ≤ (((n:ℝ)+1)/861) * f n := by
  have p : 0 < R := by linarith [hR.1]
  have g : 0 < 1/R := by positivity
  have h := ratio_upper (leptons hu hv) g n
  rw [ratio_eq _ g, show (leptons hu hv).count = 3 by rfl, Nat.cast_ofNat] at h
  apply (div_le_iff₀ (contribution_pos _ g n)).mp
  refine h.trans ((mul_le_mul_of_nonneg_right
    (show 3 * (1/R) / (6*π) ≤ 1/861 by field_simp; linarith [(coupling_window hR).1])
    (show 0 ≤ (n:ℝ)+1 by positivity)).trans_eq (by ring))

private theorem split (f : ℕ → ℝ) (L j : ℕ) (hj : j ≤ L) :
    (∑ i ∈ Finset.Icc j L, f i) = f j + ∑ i ∈ Finset.Icc (j+1) L, f i := by
  have h : Finset.Icc j L = insert j (Finset.Icc (j+1) L) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp)]

private theorem combine {a b c d t : ℝ} (ha : 10 ^ 20 * a < 5.93)
    (ab : b ≤ ((5 + 1) / 861) * a) (bc : c ≤ ((6 + 1) / 861) * b)
    (cd : d ≤ ((7 + 1) / 861) * c) (dt : t ≤ 854 * d) :
    10 ^ 20 * (a+(b+(c+t))) < 6 := by
  linarith

private theorem sum_bound (f : ℕ → ℝ) (L : ℕ) (hL : L = 861)
    (pos : ∀ i, 0 < f i) (ord : 10 ^ 20 * f 5 ∈ Ioo (5.09 : ℝ) 5.93)
    (step : ∀ i : ℕ, f (i + 1) ≤ (((i:ℝ)+1)/861) * f i)
    (dec : ∀ i < L, f (i + 1) < f i) :
    10 ^ 20 * (∑ i ∈ Finset.Icc 5 L, f i) ∈ Ioo (5 : ℝ) 6 := by
  have tail : ∀ i : ℕ, 8 ≤ i → i ≤ L → f i ≤ f 8 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n hn ih =>
      intro h
      exact le_trans (dec n (by omega)).le (ih (by omega))
  have s : (∑ i ∈ Finset.Icc 8 L, f i) ≤ 854 * f 8 := by
    refine (Finset.sum_le_sum (s := Finset.Icc 8 L) (fun i hi =>
      tail i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [hL]
    norm_num
  rw [split f L 5 (by omega)]
  constructor
  · have z := Finset.sum_nonneg (s := Finset.Icc 6 L) (fun i _ => (pos i).le)
    exact lt_of_lt_of_le ((show (5:ℝ) < 5.09 by norm_num).trans ord.1)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right z) (by positivity))
  have a := step 5
  have b := step 6
  have c := step 7
  simp only [Nat.cast_ofNat] at a b c
  rw [split f L 6 (by omega), split f L 7 (by omega)]
  exact combine ord.2 a b c s

/-- Include all repeated one-loop lepton polarizations from six loops
through 862 loops, with the masses and coupling allowed to vary. -/
theorem after_five (hR : R ∈ Icc 137.035 137.037) :
    10 ^ 20 * (∑ i ∈ Finset.Icc 5 861, contribution (leptons hu hv) (1/R) i) ∈
      Ioo (5 : ℝ) 6 := by
  let f := contribution (leptons hu hv) (1/R)
  have p : 0 < R := by linarith [hR.1]
  have pos (i : ℕ) : 0 < f i := contribution_pos _ (by positivity) i
  have ord : 10 ^ 20 * f 5 ∈ Ioo (5.09 : ℝ) 5.93 := order_six hu hv hR
  have step (i : ℕ) : f (i+1) ≤ (((i:ℝ)+1)/861) * f i := lepton_step hu hv hR i
  have dec := (three_turn (leptons hu hv) rfl (lepton_floor hu hv) hR).1
  exact sum_bound f 861 rfl pos ord step dec

end Zitter.BubbleChain
