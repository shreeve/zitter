/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCoulombIntegral

/-!
# The least partial-wave level with finite probability and finite Coulomb integral
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z k E r : ℝ} {V P Q : ℝ → ℝ} {a : Orbital}

theorem Channel.density_step (h : Channel k m E V P Q) (hr : 0 < r) :
    HasDerivAt (density P Q)
      (-2 * k * (balance P Q r / r) - 2 * m * flow P Q r) r := by
  refine (((h.upper _ hr).pow 2).add ((h.lower _ hr).pow 2)).congr_deriv ?_
  simp only [balance, flow, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem Channel.derivative_int (h : Channel k m E V P Q)
    (p : IntegrableOn (density P Q) (Ioi 0))
    (q : IntegrableOn (fun r => density P Q r / r) (Ioi 0)) :
    IntegrableOn (fun r => -2 * k * (balance P Q r / r) - 2 * m * flow P Q r) (Ioi 0) := by
  have u : ContinuousOn P (Ioi 0) := fun _ hr => (h.upper _ hr).continuousAt.continuousWithinAt
  have v : ContinuousOn Q (Ioi 0) := fun _ hr => (h.lower _ hr).continuousAt.continuousWithinAt
  have c : ContinuousOn (fun r => balance P Q r / r) (Ioi 0) :=
    ((u.pow 2).sub (v.pow 2)).div continuousOn_id (fun _ hr => (mem_Ioi.mp hr).ne')
  have d : ContinuousOn (flow P Q) (Ioi 0) := (continuousOn_const.mul u).mul v
  have i : IntegrableOn (fun r => balance P Q r / r) (Ioi 0) := by
    apply q.integrable.mono' (c.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mem_Ioi.mp hr)]
    exact div_le_div_of_nonneg_right (balance_abs _ _ _) (mem_Ioi.mp hr).le
  have j : IntegrableOn (flow P Q) (Ioi 0) := by
    apply p.integrable.mono' (d.aestronglyMeasurable measurableSet_Ioi)
    exact Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact flow_abs P Q r
  exact (i.integrable.const_mul (-2 * k)).sub (j.integrable.const_mul (2 * m))

/-- Use logarithmic radius. Both the density and its first derivative in
this coordinate are integrable on the entire line. -/
theorem finite_limits {N D : ℝ → ℝ} (p : IntegrableOn N (Ioi 0))
    (q : IntegrableOn (fun r => N r / r) (Ioi 0))
    (j0 : IntegrableOn D (Ioi 0)) (d0 : ∀ {r : ℝ}, 0 < r → HasDerivAt N (D r) r) :
    Tendsto N (𝓝[>] 0) (𝓝 0) ∧ Tendsto N atTop (𝓝 0) := by
  have i : Integrable (N ∘ exp) := by
    apply ((integrable_comp_exp _).mpr q).congr
    filter_upwards with t
    simp only [smul_eq_mul, Function.comp_apply]
    field_simp
  have j := (integrable_comp_exp D).mpr j0
  have d (t : ℝ) : HasDerivAt (N ∘ exp) (exp t • D (exp t)) t :=
    ((d0 (exp_pos t)).comp t (hasDerivAt_exp t)).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have l := (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun t _ => d t)
    j.integrableOn i.integrableOn).comp tendsto_log_nhdsGT_zero
  have x : Tendsto N (𝓝[>] 0) (𝓝 0) := by
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Function.comp_apply, exp_log (mem_Ioi.mp hr)]
  have y := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun _ hr => d0 hr)
    j0 p
  exact ⟨x, y⟩

theorem Channel.regularity (h : Channel k m E V P Q)
    (p : IntegrableOn (density P Q) (Ioi 0))
    (q : IntegrableOn (fun r => density P Q r / r) (Ioi 0)) (w : 0 < weight P Q) :
    Regular P Q := by
  obtain ⟨x, y⟩ := finite_limits p q (h.derivative_int p q) (fun hr => h.density_step hr)
  have a' {L : Filter ℝ} (t : Tendsto (density P Q) L (𝓝 0)) :
      Tendsto P L (𝓝 0) ∧ Tendsto Q L (𝓝 0) := by
    have e := t.sqrt
    rw [Real.sqrt_zero] at e
    constructor
    · refine squeeze_zero_norm (fun r => ?_) e
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · refine squeeze_zero_norm (fun r => ?_) e
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨(a' x).1, (a' x).2, (a' y).1, (a' y).2, ?_⟩
  by_contra! n
  have g : weight P Q = 0 := by
    unfold weight
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))
      (fun r hr => by simp [density, (n r hr).1, (n r hr).2])]
    simp
  exact w.ne' g

/-- A comparison set defined by finiteness of integrals, with no assumed
endpoint conditions. The radial measure is dr in this convention. -/
def finiteLevels (m : ℝ) (V : ℝ → ℝ) : Set ℝ :=
  {E | -m < E ∧ ∃ (k : ℤ) (P Q : ℝ → ℝ), Channel k m E V P Q ∧
    IntegrableOn (density P Q) (Ioi 0) ∧
    IntegrableOn (fun r => density P Q r / r) (Ioi 0) ∧ 0 < weight P Q}

theorem finite_subset (m : ℝ) (V : ℝ → ℝ) : finiteLevels m V ⊆ partialLevels m V := by
  rintro E ⟨e, k, P, Q, h, p, q, w⟩
  exact ⟨e, k, P, Q, h, h.regularity p q w⟩

theorem Fits.finite_least (f : Fits m z V a) : IsLeast (finiteLevels m V) a.E := by
  refine ⟨⟨f.above, -1, a.P, a.Q, ?_, f.localized.norm, f.coulomb_int,
    f.radial.weight_pos f.regular f.localized⟩, fun _ h => f.least_all.2 (finite_subset m V h)⟩
  simpa using f.radial.channel

end Zitter.BoundElectron
