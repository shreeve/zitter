/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainCrossing
import Zitter.ChainPairOrder

/-!
# A sign-free evaluation of powers of a subtracted response

Align the polynomial multiplier with the sign of the discontinuity.
For densities with ordered translation ratios the reweighted integral
is unchanged and equals its own absolute integral. Equal-mass fermion
loops satisfy the hypotheses. Sums over different mass thresholds
require a separate check.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Polynomial

variable {f : ℝ → ℝ} {a K x v : ℝ}

/-- The sign-corrected integrand. Normalize the polynomial at the
pole of the kernel. The discontinuity itself can have both signs. -/
def aligned (f : ℝ → ℝ) (a : ℝ) (n : ℕ) (x v : ℝ) :=
  (align a (phase f) n).eval v * (signed f (n+1) v / (v + 1/x)) /
    (align a (phase f) n).eval (-1/x)

theorem aligned_nonneg (o : AntitoneOn (phase f) (Ioo 0 a))
    (pos : ∀ u ∈ Ioo (0 : ℝ) a, 0 < f u)
    (stop : ∀ u ∈ Ioo (0 : ℝ) 1, a ≤ u → f u = 0) (ha : 0 ≤ a)
    (n : ℕ) (hx : 0 < x) (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 ≤ aligned f a n x v := by
  rw [aligned,signed_phase,← mul_div_assoc]
  have m := hv.1
  refine div_nonneg (div_nonneg ?_ (by positivity)) (align_pos ha hx _ _).le
  by_cases h : v < a
  · rw [mul_left_comm]
    exact mul_nonneg (mul_nonneg (pos _ ⟨m,h⟩).le (pow_nonneg (norm_nonneg _) _))
      (align_sign o ⟨m,h⟩ n)
  simp [stop v hv (le_of_not_gt h)]

variable (hf : Continuous f) (hk : 0 ≤ K)
  (b : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ K)
  (modulus : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ K * √|u - v|)

include hf hk b modulus in
theorem aligned_identity (ha : 0 ≤ a) (n : ℕ) (hx : 0 < x) :
    IntegrableOn (aligned f a n x) (Icc 0 1) ∧
      (∫ v in Icc (0 : ℝ) 1, aligned f a n x v) =
        (∫ v in Icc (0 : ℝ) 1, f v / (v + 1/x)) ^ (n+1) := by
  let p := align a (phase f) n
  have i := signed_int hf hk b modulus (n+1)
  have e (t : ℝ) (ht : 0 < t) :=
    dispersion hf hk b modulus (show 0 < 1/t by positivity) (Nat.succ_pos n)
  have l := (cancellations hf.continuousOn.integrableOn_Icc i e).1
  refine ⟨((kernel_int i hx).continuousOn_mul p.continuous.continuousOn
    isCompact_Icc).div_const _,?_⟩
  unfold aligned
  rw [integral_div,at_polynomial i hx l (align_degree _ _ n),e x hx,
    mul_div_cancel_left₀ _ (align_pos ha hx _ _).ne']

include hf hk b modulus in
/-- Absolute and signed integrals agree exactly, for every power and
every positive spacelike argument. No distributional terms are used. -/
theorem sign_free (ha : a ∈ Ioc (0 : ℝ) 1)
    (nonneg : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u)
    (pos : ∀ u ∈ Ioo (0 : ℝ) a, 0 < f u)
    (stop : ∀ u ∈ Ioo (0 : ℝ) 1, a ≤ u → f u = 0)
    (ord : ∀ u ∈ Ioo (0 : ℝ) a, ∀ v ∈ Ioo (0 : ℝ) a, u ≤ v →
      ∀ t ∈ Icc (-u) (1 - v), f (v + t) * t / f v ≤ f (u + t) * t / f u)
    (n : ℕ) (hx : 0 < x) :
    IntegrableOn (aligned f a n x) (Icc 0 1) ∧
    (∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ aligned f a n x v) ∧
    (∫ v in Icc (0 : ℝ) 1, aligned f a n x v) =
      (∫ v in Icc (0 : ℝ) 1, f v / (v + 1/x)) ^ (n+1) ∧
    variation (aligned f a n x) = (∫ v in Icc (0 : ℝ) 1, f v / (v + 1/x)) ^ (n+1) := by
  have o := phase_order pos (hilbert_order hf hk modulus nonneg ha.2 ord)
  have p (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :=
    aligned_nonneg o pos stop ha.1.le n hx hv
  obtain ⟨i,e⟩ := aligned_identity hf hk b modulus ha.1.le n hx
  refine ⟨i,p,e,Eq.trans ?_ e⟩
  refine integral_congr_ae ?_
  filter_upwards [interior_ae] with v hv
  exact abs_of_nonneg (p v hv)

end Cut

end Zitter.BubbleChain
