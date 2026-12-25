/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertIdentity

/-!
# Verified global comparison with a finite test function
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


theorem Envelope.compare (h : Envelope k z d σ P Q A D H) (f : Shot k 1 (debye z d) F)
    (p : 0 < z) (hd : 0 < d) (hr : 0 < r) :
    0 < σ * (F r - H (r / d)) := by
  have y (s : ℝ) (hs : 0 ≤ s) := h.trace _ (div_nonneg hs hd.le)
  have b (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun x => H (x / d))
      (turn P Q A D z d s) s :=
    (y s hs).deriv (h.upper _) (h.lower _)
  have w : ∀ᶠ x in 𝓝[>] 0, |H (x / d) - startAngle k| < π / 4 := by
    have i : |H (0 / d) - startAngle k| < π / 4 := by
      simpa using h.initial
    exact (((b _ le_rfl).continuousAt.sub_const (startAngle k)).abs.eventually
      (gt_mem_nhds i)).filter_mono nhdsWithin_le_nhds
  let J := fun x => z * (σ * defect k (z * d) (z ^ 2) P Q A D (x / d)) /
        (P (x / d) ^ 2 + (z * Q (x / d)) ^ 2)
  have a (x : ℝ) (hx : 0 ≤ x) : 0 < J x :=
    div_pos (mul_pos p (h.sign _ (div_nonneg hx hd.le))) (y x hx).size
  have t : ContinuousAt J 0 := by
    have i : Continuous P := continuous_iff_continuousAt.mpr (fun x => (h.upper x).continuousAt)
    have j : Continuous Q := continuous_iff_continuousAt.mpr (fun x => (h.lower x).continuousAt)
    have l := h.smoothA
    have m := h.smoothD
    unfold J defect
    fun_prop (disch := first | exact (y _ le_rfl).size.ne' | positivity)
  refine f.compare_curve (fun x hx => b x hx.le) w ?_ (a 0 le_rfl) ?_ hr
  · intro x hx
    apply pos_of_mul_pos_right _ hx.le
    rw [defect_eq hx hd _ _ _ _ (y x hx.le)]
    exact a x hx.le
  apply (t.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using
    (defect_eq (mem_Ioi.mp hx) hd P Q A D (y x (mem_Ioi.mp hx).le) σ k).symm

end Zitter.BoundElectron.Parity
