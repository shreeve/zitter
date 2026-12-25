/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundOneProbe

/-!
# Carbon and silicon as conditional error budgets
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Interval arithmetic for the point-nucleus Dirac contribution.
The endpoints for the reciprocal fine-structure constant are the 2022
CODATA central value plus or minus one quoted standard uncertainty,
used as deterministic hypotheses only. -/
private theorem g_interval (Z L U : ℝ) (hz : 0 < Z) (h : Z < 137)
    (l : 0 < inferred L) (u : 0 < inferred U)
    (sl : (inferred L) ^ 2 < 1 - (Z / 137.035999156) ^ 2)
    (su : 1 - (Z / 137.035999198) ^ 2 < (inferred U) ^ 2)
    {d : ℝ} (lo : 137.035999156 ≤ d) (hi : d ≤ 137.035999198) :
    L < diracG (Z / d) ∧ diracG (Z / d) < U := by
  have hd : 0 < d := by linarith
  have ha : 0 < Z / d := by positivity
  have hu : Z / d < 1 := (div_lt_one hd).mpr (by linarith)
  have g := root_pos ha hu
  have e := root_sq ha hu
  have s := pow_le_pow_left₀ ha.le (div_le_div_of_nonneg_left hz.le (by norm_num) lo) 2
  have t := pow_le_pow_left₀ (show 0 ≤ Z / 137.035999198 by positivity)
    (div_le_div_of_nonneg_left hz.le hd hi) 2
  have left : inferred L < root (Z / d) := by nlinarith
  have right : root (Z / d) < inferred U := by nlinarith
  unfold diracG
  unfold inferred at left right
  constructor <;> linarith only [left, right]

theorem carbon_point {d : ℝ} (lo : 137.035999156 ≤ d) (hi : d ≤ 137.035999198) :
    1.9987213543923 < diracG (6 / d) ∧ diracG (6 / d) < 1.9987213543932 := by
  apply g_interval _ _ _ _ _ _ _ _ _ lo hi <;> norm_num [inferred]

theorem silicon_point {d : ℝ} (lo : 137.035999156 ≤ d) (hi : d ≤ 137.035999198) :
    1.9930235715589 < diracG (14 / d) ∧ diracG (14 / d) < 1.9930235715633 := by
  apply g_interval _ _ _ _ _ _ _ _ _ lo hi <;> norm_num [inferred]

/-- Each finite-size input is an illustrative upper limit on the shift of
the static Dirac contribution alone. A total g including QED, recoil, etc.
cannot be used as that contribution. The bounds are absolute probabilities. -/
theorem ion_probability {m E b d : ℝ} {P Q : ℝ → ℝ}
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (lo : 137.035999156 ≤ d) (hi : d ≤ 137.035999198)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (reg : Regular P Q) (p : ∀ r, 0 < r → 0 < P r) :
    let z := μ.real univ
    let shift := readout m b (shells μ) P Q - diracG z
    let ref := spinor (ground m z) (small m z) spinUp
    let ψ := spinor P Q spinUp
    (z = 6 / d → shift ≤ 0.000000000410 →
      ∀ s : Set Position, MeasurableSet s → |chance ψ s - chance ref s| < 0.000000642) ∧
    (z = 14 / d → shift ≤ 0.0000000205 →
      ∀ s : Set Position, MeasurableSet s → |chance ψ s - chance ref s| < 0.00000588) := by
  have hd : 0 < d := by linarith
  have bound {a C : ℝ} (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
      (q : readout m b (shells μ) P Q - diracG (μ.real univ) ≤ a)
      (g : 2 * a < C * (2 - diracG (μ.real univ))) (s : Set Position) (hs : MeasurableSet s) :
      |chance (spinor P Q spinUp) s - chance
        (spinor (ground m (μ.real univ)) (small m (μ.real univ)) spinUp) s| < C := by
    have t := one_probe_probability μ hz hu hm ha hb h reg p
    have w : 0 < 2 - diracG (μ.real univ) := by rw [diracG]; linarith [root_lt_one hz hu]
    apply (t.2.2.2.2 s hs).trans_lt
    rw [← mul_div_assoc, div_lt_iff₀ w]
    linarith
  dsimp only
  constructor
  · intro z q s hs
    exact bound (by rw [z]; positivity) (by rw [z, div_lt_one hd]; linarith) q
      (by rw [z]; linarith [(carbon_point lo hi).2]) s hs
  · intro z q s hs
    exact bound (by rw [z]; positivity) (by rw [z, div_lt_one hd]; linarith) q
      (by rw [z]; linarith [(silicon_point lo hi).2]) s hs

end Zitter.BoundElectron
