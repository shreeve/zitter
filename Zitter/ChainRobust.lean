/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainRecovery

/-!
# Optimal recovery at all momenta and after the magnetic integration

The shape of the noise bound |W| and the number of known moments
are independent of the signal. One set of nodes gives every optimal
readout. The same two possible signals certify every minimum.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Recovery

variable {p : ℝ[X]} {W g H : ℝ → ℝ} {x : ℝ} {n : ℕ}

/-- Kernel for a single spacelike reading. The normalization point
is outside the physical cut for x > 0. -/
def spacelike (p : ℝ[X]) (x v : ℝ) :=
  p.eval v / (v + 1/x) / p.eval (-1/x)

private theorem per (p : ℝ[X]) (x : ℝ) (g : ℝ → ℝ) :
    (fun v => spacelike p x v * g v) =
      fun v => (p.eval v * (g v / (v + 1/x))) / p.eval (-1/x) := by
  ext v
  unfold spacelike
  ring

theorem point_int (p : ℝ[X]) (hx : 0 < x) (i : IntegrableOn g (Icc 0 1)) :
    IntegrableOn (fun v => spacelike p x v * g v) (Icc 0 1) := by
  rw [per]
  exact ((Cut.kernel_int i hx).continuousOn_mul p.continuous.continuousOn
    isCompact_Icc).div_const _

theorem ordinary (x : ℝ) (g : ℝ → ℝ) :
    readout (spacelike 1 x) g = ∫ v in Icc (0 : ℝ) 1, g v / (v + 1/x) := by
  rw [readout,per]
  simp only [eval_one,one_mul,div_one]

theorem point_exact (d : p.natDegree ≤ n) (h : ∀ z ≤ 0, 0 < p.eval z)
    (hx : 0 < x) (i : IntegrableOn g (Icc 0 1))
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0) :
    readout (spacelike p x) g = readout (spacelike 1 x) g := by
  have q := h (-1/x) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  rw [ordinary,readout,per,integral_div,Cut.at_polynomial i hx z d,mul_div_cancel_left₀ _ q.ne']

theorem point_upper (i : IntegrableOn W (Icc 0 1)) (d : p.natDegree ≤ n)
    (h : ∀ z ≤ 0, 0 < p.eval z) (hx : 0 < x) :
    Accurate (spacelike 1 x) W n (readout (spacelike p x)) (radius (spacelike p x) W) :=
  linear_bound i (fun _ j => point_int _ hx j)
    (fun _ j _ z => ⟨point_int _ hx j,point_exact d h hx j z⟩)

theorem static_upper (i : IntegrableOn W (Icc 0 1)) (d : p.natDegree ≤ n)
    (h : ∀ z ≤ 0, 0 < p.eval z) :
    Accurate (Static.kernel 1) W n (readout (Static.kernel p)) (radius (Static.kernel p) W) :=
  linear_bound i (fun _ j => Static.magnetic_int h j)
    (fun _ j s z => ⟨(Static.plain j).1,(Static.preserves h d _ j s z).2⟩)

theorem aligned_value (sign : ∀ v ≥ 0, 0 ≤ H v ↔ 0 ≤ p.eval v) (W : ℝ → ℝ) :
    readout H (Cut.dual p W) = radius H W := by
  apply integral_congr_ae
  filter_upwards [Cut.interior_ae] with v hv
  rw [abs_mul,Cut.dual]
  split
  next e => rw [abs_of_nonneg ((sign v hv.1.le).mpr e)]
  next e => rw [abs_of_neg (lt_of_not_ge (mt (sign v hv.1.le).mp e)),neg_mul,mul_neg]

theorem dual_support (s : ∀ v ≥ 1 / 4, W v = 0) (p : ℝ[X]) :
    ∀ v > 1 / 4, Cut.dual p W v = 0 := by
  intro v h
  simp [Cut.dual,s v h.le]

theorem point_sign (h : ∀ z ≤ 0, 0 < p.eval z) (hx : 0 < x) :
    ∀ v ≥ 0, 0 ≤ spacelike p x v ↔ 0 ≤ p.eval v := by
  intro v hv
  have q := h (-1/x) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  rw [spacelike,le_div_iff₀ q,zero_mul,le_div_iff₀ (by positivity : 0 < v + 1/x),zero_mul]

theorem static_sign (h : ∀ z ≤ 0, 0 < p.eval z) :
    ∀ v ≥ 0, 0 ≤ Static.kernel p v ↔ 0 ≤ p.eval v := by
  intro v hv
  simpa only [mul_one] using Static.sign h hv 1

/-- Exact minimax error for the full magnetic integral. Nonlinear
estimators using every value of the observed function may compete. -/
theorem static_recovery (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (d : p.natDegree ≤ n) (h : ∀ z ≤ 0, 0 < p.eval z)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0) :
    readout (Static.kernel 1) (Cut.dual p W) = radius (Static.kernel p) W ∧
      IsLeast {r | ∃ A, Accurate (Static.kernel 1) W n A r} (radius (Static.kernel p) W) := by
  have j := Cut.dual_int p i
  have t := dual_support s p
  have e : readout (Static.kernel 1) (Cut.dual p W) = radius (Static.kernel p) W :=
    (Static.preserves h d _ j t z).2.symm.trans (aligned_value (static_sign h) W)
  exact ⟨e,certificate (static_upper i d h) j t z (Cut.abs_dual p W) e⟩

/-- The same opposite pair of signals gives the exact minimax
error for the ordinary Cauchy integral at every x > 0. -/
theorem point_recovery (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (d : p.natDegree ≤ n) (h : ∀ z ≤ 0, 0 < p.eval z)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0)
    (hx : 0 < x) :
    readout (spacelike 1 x) (Cut.dual p W) = radius (spacelike p x) W ∧
      IsLeast {r | ∃ A, Accurate (spacelike 1 x) W n A r} (radius (spacelike p x) W) := by
  have j := Cut.dual_int p i
  have e := (point_exact d h hx j z).symm.trans (aligned_value (point_sign h hx) W)
  exact ⟨e,certificate (point_upper i d h hx) j (dual_support s p) z (Cut.abs_dual p W) e⟩

/-- Existence of a common optimal sampling rule for arbitrary integrable
noise profiles on the cut. The number n of exact moments need not be
tied to the order of a diagram. -/
theorem universal_recovery (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0) (n : ℕ) :
    ∃ (p : ℝ[X]) (b : Finset ℝ), p.degree = n ∧ (∀ z ≤ 0, 0 < p.eval z) ∧
      b.card = n ∧ (∀ u ∈ b, u ∈ Ioo (0 : ℝ) (1/4) ∧ p.eval u = 0) ∧
      (∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0) ∧
      Accurate (Static.kernel 1) W n (readout (Static.kernel p)) (radius (Static.kernel p) W) ∧
      IsLeast {r | ∃ A, Accurate (Static.kernel 1) W n A r} (radius (Static.kernel p) W) ∧
      ∀ x > 0,
        Accurate (spacelike 1 x) W n (readout (spacelike p x)) (radius (spacelike p x) W) ∧
        IsLeast {r | ∃ A, Accurate (spacelike 1 x) W n A r} (radius (spacelike p x) W) := by
  obtain ⟨p,d,h,z⟩ := Cut.exterior i nz n
  obtain ⟨b,c,t⟩ := Cut.interior_nodes i s nz d z
  have k := natDegree_le_of_degree_le d.le
  exact ⟨p,b,d,h,c,t,z,static_upper i k h,(static_recovery i s k h z).2,
    fun _ hx => ⟨point_upper i k h hx,(point_recovery i s k h z hx).2⟩⟩

end Recovery

end Zitter.BubbleChain
