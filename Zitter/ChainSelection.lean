/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainEleven
import Zitter.ChainObstruction

/-!
# Exact cancellation removal at the selected mixed orders

For every spacelike momentum, the three charged leptons can be
combined before taking any power through five or power eleven.
The reweighted dispersive integrand is nonnegative at every
interior point and has the prescribed analytic value. Its condition number is one.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {u w v x α : ℝ} {n : ℕ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hw : w ∈ Icc (0.000287566 : ℝ) 0.000287604)

private theorem positive_product (hα : 0 < α) (hn : n ≤ 4 ∨ n = 10)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    let S := leptons hu hw
    let f := combined S α
    0 ≤ (align (1 / 4) (phase f) n).eval v * spectrum S α (n+1) v := by
  have ord : ∀ c ∈ levels n, ∀ t ∈ Ioo (0 : ℝ) (1 / 4), ∀ r ∈ Ioo (0 : ℝ) (1 / 4),
      t < r → c ≤ phase (combined (leptons hu hw) α) r →
        c ≤ phase (combined (leptons hu hw) α) t := by
    rcases hn with l|rfl
    · exact ordered hu hw hα l
    exact eleven_ordered hu hw hα
  by_cases e : v < 1 / 4
  · have a : v ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hv.1,e⟩
    dsimp only
    rw [spectrum,signed_phase,mul_left_comm]
    exact mul_nonneg (mul_nonneg (positive hu hw hα a).le (pow_nonneg (norm_nonneg _) _))
      (align_sign_at n ord a)
  dsimp only
  rw [spectral_support _ _ _ (le_of_not_gt e),mul_zero]

/-- Explicit sign-removing polynomial, with a positive value outside
the cut and a degree supported by the vanishing inverse moments. -/
theorem positive_polynomial (hα : 0 < α) (hn : n ≤ 4 ∨ n = 10) (hx : 0 < x) :
    let S := leptons hu hw
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ p.eval (-1 / x) = 1 ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ p.eval v * spectrum S α (n+1) v := by
  let y := phase (combined (leptons hu hw) α)
  let q := align (1 / 4) y n
  have p : 0 < q.eval (-1 / x) := align_pos (by norm_num) hx y n
  refine ⟨Polynomial.C (q.eval (-1 / x))⁻¹ * q,
    (Polynomial.natDegree_C_mul_le ..).trans (align_degree _ _ n), ?_, ?_⟩
  · rw [Polynomial.eval_mul,Polynomial.eval_C,inv_mul_cancel₀ p.ne']
  intro v hv
  rw [Polynomial.eval_mul,Polynomial.eval_C,mul_assoc]
  exact mul_nonneg (inv_pos.mpr p).le (positive_product hu hw hα hn hv)

/-- Powers one through five and eleven.
The raw spectrum can have both signs despite this exact formula. -/
theorem condition_one (hα : 0 < α) (hn : n ≤ 4 ∨ n = 10) (hx : 0 < x) :
    let S := leptons hu hw
    let g := aligned (combined S α) (1 / 4) n x
    IntegrableOn g (Icc 0 1) ∧ (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ g v) ∧
      (∫ v in Icc (0 : ℝ) 1, g v) = response S α x ^ (n+1) ∧
      variation g / |response S α x ^ (n+1)| = 1 := by
  let S := leptons hu hw
  let y := phase (combined S α)
  let p := align (1 / 4) y n
  let g := aligned (combined S α) (1 / 4) n x
  have h : 0 < p.eval (-1 / x) := align_pos (by norm_num) hx y n
  have i := spectral_int S α (n+1)
  have b (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : 0 ≤ g v := by
    have a := hv.1
    rw [show g v = p.eval v * (spectrum S α (n+1) v / (v+1/x)) / p.eval (-1 / x) from rfl,
      ← mul_div_assoc]
    exact div_nonneg (div_nonneg (positive_product hu hw hα hn hv) (by positivity)) h.le
  have e : (∫ v in Icc (0 : ℝ) 1, g v) = response S α x ^ (n+1) := by
    change (∫ v in Icc (0 : ℝ) 1, p.eval v * (spectrum S α (n+1) v / (v+1/x)) /
      p.eval (-1 / x)) = _
    rw [integral_div,at_polynomial i hx (signed_moments S α n).1
      (show p.natDegree ≤ n from align_degree _ _ n),mul_div_cancel_left₀ _ h.ne',
      ← chain_dispersion S α (Nat.succ_pos n) hx]
  have w : variation g = response S α x ^ (n+1) := by
    refine Eq.trans ?_ e
    apply integral_congr_ae
    filter_upwards [interior_ae] with v hv
    exact abs_of_nonneg (b _ hv)
  refine ⟨((kernel_int i hx).continuousOn_mul p.continuous.continuousOn
    isCompact_Icc).div_const _,b,e,?_⟩
  have q := pow_pos (response_pos S hα hx) (n+1)
  change variation g / |response S α x ^ (n+1)| = 1
  rw [w,abs_of_pos q,div_self q.ne']

/-- Exact order classification. The index n is the degree budget.
The photon line contains n+1 insertions. Values on null sets are
irrelevant to the impossibility theorem. -/
theorem classification (hα : 0 < α) (hx : 0 < x) (n : ℕ) :
    let S := leptons hu hw
    (∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ p.eval (-1 / x) = 1 ∧
      ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1),
        0 ≤ p.eval v * spectrum S α (n + 1) v) ↔
      n + 1 ≤ 5 ∨ n + 1 = 11 := by
  constructor
  · rintro ⟨p,h,e,s⟩
    have nz : p ≠ 0 := by intro q; simp [q] at e
    by_contra! k
    exact no_multiplier hu hw hα (by omega) (by omega) nz h s
  intro k
  obtain ⟨p,h,e,s⟩ := positive_polynomial hu hw hα (n := n) (by omega) hx
  refine ⟨p,h,e,?_⟩
  filter_upwards [interior_ae] with v hv
  exact s v hv

end Mixed

end Zitter.BubbleChain
