/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPlasmaField

/-!
# Signed differential comparisons at a singular endpoint
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


theorem origin_sine (f : |x - startAngle k| < π / 4)
    (g : |y - startAngle k| < π / 4) (i : x ≤ y) :
    k * sin (2 * y) ≤ k * sin (2 * x) := by
  have q (u : ℝ) (p : |u - startAngle k| < π / 4) :
      2 * (u - startAngle k) ∈ Icc (-(π/2)) (π/2) := by
    obtain ⟨a,b⟩ := abs_lt.mp p
    constructor <;> linarith only [a,b]
  have b (u : ℝ) : k * sin (2 * u) = -|k| * sin (2 * (u - startAngle k)) := by
    simpa only [add_sub_cancel] using (start_turn k (u - startAngle k)).1
  rw [b,b]
  exact mul_le_mul_of_nonpos_left
    (monotoneOn_sin (q _ f) (q _ g) (by linarith only [i])) (neg_nonpos.mpr (abs_nonneg _))

theorem origin_delta (hr : 0 < r) (f : |x - startAngle k| < π / 4)
    (g : |y - startAngle k| < π / 4) (i : σ * (x - y) ≤ 0) (e : ℝ) (V : ℝ → ℝ) :
    -(2 * |σ|) ≤ σ * (phaseField k e V r x - phaseField k e V r y) := by
  have j : 0 ≤ σ * (k * sin (2 * x) - k * sin (2 * y)) := by
    rcases (mul_nonpos_iff.mp i).symm with b|b
    · exact mul_nonneg_of_nonpos_of_nonpos b.1
        (sub_nonpos.mpr (origin_sine g f (sub_nonneg.mp b.2)))
    exact mul_nonneg b.1 (sub_nonneg.mpr (origin_sine f g (sub_nonpos.mp b.2)))
  have t := mul_le_mul_of_nonneg_left ((abs_sub (cos (2 * x)) (cos (2 * y))).trans
    (add_le_add (abs_cos_le_one _) (abs_cos_le_one _))) (abs_nonneg σ)
  rw [← abs_mul] at t
  have h : σ * (phaseField k e V r x - phaseField k e V r y) =
      (σ * (k * sin (2 * x) - k * sin (2 * y))) / r -
        σ * (cos (2 * x) - cos (2 * y)) := by unfold phaseField; ring
  rw [h]
  linarith only [(abs_le.mp t).2,div_nonneg j hr.le]

theorem rises_from_zero (d : ∀ x, 0 < x → HasDerivAt H (G x) x)
    (i : ∀ x, 0 < x → H x = 0 → 0 < G x)
    (p : 0 < c) (b : ∀ᶠ x in 𝓝[>] 0, a ≤ H x)
    (w : ∀ᶠ x in 𝓝[>] 0, H x ≤ 0 → c / x - 1 ≤ G x)
    (hr : 0 < r) : 0 < H r := by
  by_contra! u
  obtain ⟨R,hR,j⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (w.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hr)))
  have q := log_left p hR (fun _ hx => d _ hx) (fun x hx l =>
    (j ⟨hx,l⟩).1 (le_of_not_gt (fun t => u.not_gt
      (upwards hx (j ⟨hx,l⟩).2.2 d i t))))
  obtain ⟨x,y,l⟩ := (b.and (q.eventually (eventually_lt_atBot a))).exists
  exact l.not_ge y

end Zitter.BoundElectron.Parity
