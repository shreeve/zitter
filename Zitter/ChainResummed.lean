/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainComparison
import Zitter.ChainTail

/-!
# A bound uniform in both the order and the cutoff

On the stated interval of logarithmic cutoffs the infinite sum exists.
Its change from the first five *uncut* terms lies in the same certified
interval as the finite, uncut sum from six loops through the least term.
No cutoff is selected as a physical law.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


variable {u v R T : ℝ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hv : v ∈ Icc (0.000287566 : ℝ) 0.000287604)

private theorem combine_cut (f : ℕ → ℝ) (w : ℝ)
    (hs : w ∈ Icc ((∑ j ∈ Finset.range 6, f j) - 6.25 / 10 ^ 22)
      ((∑ j ∈ Finset.range 7, f j) + 15 * f 7))
    (ho : 10 ^ 20 * f 5 ∈ Ioo (5.09 : ℝ) 5.93)
    (step : ∀ i : ℕ, f (i+1) ≤ (((i:ℝ)+1)/861) * f i) :
    10 ^ 20 * (w - ∑ j ∈ Finset.range 5, f j) ∈ Ioo (5 : ℝ) 6 := by
  have a := step 5
  have b := step 6
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at a b
  rw [Finset.sum_range_succ (n := 6), Finset.sum_range_succ (n := 5)] at hs
  constructor
  · linarith only [ho.1,hs.1]
  linarith only [ho.2,hs.2,a,b]

/-- Compare an actual infinite sum below a cutoff with the reference
of five complete orders integrated over all momenta. Here T is in t,
with Q²/mₑ² = exp(t) + exp(-t) - 2. The masses and charge are inputs. -/
theorem cutoff_after_five (hR : R ∈ Icc 137.035 137.037) (hT : T ∈ Icc (24 : ℝ) 400) :
    let S := leptons hu hv
    let w := ∫ t in Ioo 0 T, geometric S (1/R) t
    HasSum (fun n => ∫ t in Ioo 0 T, termAt S (1/R) n t) w ∧
      10 ^ 20 * (w - ∑ j ∈ Finset.range 5, contribution S (1/R) j) ∈ Ioo (5 : ℝ) 6 := by
  have p : 0 < R := by linarith [hR.1]
  have h : 0 < 1/R := by positivity
  have a : 1/R / π ≤ 1/400 := by
    field_simp
    linarith only [(coupling_window hR).1]
  have b : (leptons hu hv).count * (1/R) / (3*π) ≤ 1/430 := by
    rw [show (leptons hu hv).count = 3 by rfl, Nat.cast_ofNat]
    field_simp
    linarith only [(coupling_window hR).1]
  exact ⟨cutoff_series _ h (cutoff_safe _ b hT),
    combine_cut _ _ (cutoff_comparison _ h a b hT) (order_six hu hv hR) (lepton_step hu hv hR)⟩

/-- Concrete, simultaneous witness. The uncut power series fails even
for these same inputs at which its cutoff counterpart converges. -/
theorem benchmark :
    let S := leptons (u := 0.00483633170) (v := 0.000287585)
      (by norm_num) (by norm_num)
    let α : ℝ := 1 / 137.035999206
    let w := ∫ t in Ioo 0 100, geometric S α t
    ¬ Summable (contribution S α) ∧
    10 ^ 20 * (∑ i ∈ Finset.Icc 5 861, contribution S α i) ∈ Ioo (5 : ℝ) 6 ∧
    HasSum (fun n => ∫ t in Ioo 0 100, termAt S α n t) w ∧
    10 ^ 20 * (w - ∑ j ∈ Finset.range 5, contribution S α j) ∈ Ioo (5 : ℝ) 6 := by
  have a : (0.00483633170 : ℝ) ∈ Icc 0.00483633159 0.00483633181 := by norm_num
  have b : (0.000287585 : ℝ) ∈ Icc 0.000287566 0.000287604 := by norm_num
  have h : (137.035999206 : ℝ) ∈ Icc 137.035 137.037 := by norm_num
  exact ⟨no_sum _ (by norm_num), after_five a b h, cutoff_after_five a b h (by norm_num)⟩

end Zitter.BubbleChain
