/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLawEnvelope

/-!
# A continuity theorem requiring only pointwise convergence of the potential
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z t Z r : ℝ} {V W : ℝ → ℝ} {a b : Orbital}

/-- The ordinary first-order energy shift is a global upper bound for
a change of source within the admissible class. -/
theorem Fits.perturbation (f : Fits m z V a) (g : Fits m t W b) :
    b.E - a.E ≤ ∫ r in Ioi (0 : ℝ), (W r - V r) * radialLaw a.P a.Q r := by
  have k := f.trial.kinetic_int f.mass
  have i := f.trial.potential_int f
  have j := f.trial.potential_int g
  refine ((sub_le_sub_right (g.density_bound f.trial).1 a.E).trans_eq ?_)
  rw [← f.density_exact, densityEnergy, densityEnergy, integral_add k j,
    integral_add k i, ← sub_div, add_sub_add_left_eq_sub]
  simp only [radialLaw, ← mul_div_assoc, sub_mul, integral_div]
  rw [integral_sub j i]
  rfl

def fieldError (m Z : ℝ) (V W : ℝ → ℝ) (r : ℝ) :=
  |effective W r - effective V r| * lawEnvelope m Z r

theorem Fits.field_bound (f : Fits m z V a) (g : Fits m t W b) (i : z ≤ Z)
    (j : t ≤ Z) (hr : 0 < r) :
    |(W r - V r) * radialLaw a.P a.Q r| ≤ fieldError m Z V W r ∧
      fieldError m Z V W r ≤ Z * lawEnvelope m Z r := by
  have p := f.bounds r hr
  have q := g.bounds r hr
  rw [point] at p q
  have k : |effective W r - effective V r| ≤ Z := by
    unfold effective
    rw [abs_le]
    constructor <;> linarith only [i, j, (div_le_iff₀ hr).mp p.1, (div_le_iff₀ hr).mp q.1,
      mul_nonpos_of_nonneg_of_nonpos hr.le p.2, mul_nonpos_of_nonneg_of_nonpos hr.le q.2]
  have u := f.law.2.2 _ hr
  have v := f.law_envelope i hr
  refine ⟨?_, mul_le_mul_of_nonneg_right k ((div_pos u hr).le.trans v)⟩
  refine le_trans (b := |effective W r - effective V r| * (radialLaw a.P a.Q r / r))
    (le_of_eq ?_) (mul_le_mul_of_nonneg_left v (abs_nonneg _))
  rw [effective, effective, ← mul_sub, abs_mul, abs_of_pos u, abs_mul, abs_neg, abs_of_pos hr]
  field_simp

theorem Fits.field_int (f : Fits m z V a) (g : Fits m t W b)
    (i : z ≤ Z) (j : t ≤ Z) (hu : Z < 1) :
    IntegrableOn (fieldError m Z V W) (Ioi 0) := by
  have k := lawEnvelope_int f.mass (f.charge.trans_le i) hu
  have u : ContinuousOn (fun r => |effective W r - effective V r|) (Ioi 0) := by
    unfold effective
    exact (((continuousOn_id.neg).mul (potential_continuous g.concave)).sub
      ((continuousOn_id.neg).mul (potential_continuous f.concave))).abs
  refine (k.integrable.const_mul Z).mono'
    ((u.aestronglyMeasurable measurableSet_Ioi).mul k.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have b := f.field_bound g i j (mem_Ioi.mp hr)
  rw [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans b.1)]
  exact b.2

theorem Fits.field_le (f : Fits m z V a) (g : Fits m t W b)
    (i : z ≤ Z) (j : t ≤ Z) (hu : Z < 1) :
    b.E - a.E ≤ ∫ r in Ioi (0 : ℝ), fieldError m Z V W r := by
  have u : IntegrableOn (fun r => (W r - V r) * radialLaw a.P a.Q r) (Ioi 0) := by
    simp only [radialLaw, ← mul_div_assoc, sub_mul]
    exact ((f.trial.potential_int g).sub (f.trial.potential_int f)).integrable.div_const _
  exact (f.perturbation g).trans (setIntegral_mono_on u (f.field_int g i j hu)
    measurableSet_Ioi (fun _ hr => (le_abs_self _).trans (f.field_bound g i j hr).1))

theorem Fits.field_stability (f : Fits m z V a) (g : Fits m t W b)
    (i : z ≤ Z) (j : t ≤ Z) (hu : Z < 1) :
    |b.E - a.E| ≤ ∫ r in Ioi (0 : ℝ), fieldError m Z V W r := by
  have h : fieldError m Z W V = fieldError m Z V W :=
    funext fun _ => by rw [fieldError, fieldError, abs_sub_comm]
  have q := g.field_le f j i hu
  rw [h] at q
  exact abs_le.mpr ⟨by linarith only [q], f.field_le g i j hu⟩

end Zitter.BoundElectron
