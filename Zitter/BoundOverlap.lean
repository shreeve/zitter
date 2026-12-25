/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLeakage

/-!
# Overlap of two Dirac waves in the same spin sector
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

/-- Radial integrand of the real inner product with the common angular
factor removed. -/
def paired (P Q U W : ℝ → ℝ) (r : ℝ) := P r * U r + Q r * W r

def overlap (P Q U W : ℝ → ℝ) := ∫ r in Ioi (0 : ℝ), paired P Q U W r

/-- Pure-state fidelity in this angular sector, independent of real amplitudes.
Use only for finite positive norms. -/
def fidelity (P Q U W : ℝ → ℝ) :=
  overlap P Q U W ^ 2 / (weight P Q * weight U W)

/-- Squared discrepancy at a freely chosen reference amplitude. -/
def discrepancy (P Q U W : ℝ → ℝ) (c r : ℝ) :=
  (P r - c * U r) ^ 2 + (Q r - c * W r) ^ 2

variable {m E A : ℝ} {V S P Q U W : ℝ → ℝ}

theorem paired_integrable (h : Radial m E V P Q) (l : Localized P Q)
    (g : Radial m A S U W) (j : Localized U W) :
    IntegrableOn (paired P Q U W) (Ioi 0) := by
  have c : ContinuousOn (paired P Q U W) (Ioi 0) := by
    intro r hr
    exact (((h.upper r hr).continuousAt.mul (g.upper r hr).continuousAt).add
      ((h.lower r hr).continuousAt.mul (g.lower r hr).continuousAt)).continuousWithinAt
  apply Integrable.mono' (l.norm.integrable.add j.norm.integrable)
    (c.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_le, paired, Pi.add_apply, density, density]
  constructor <;> nlinarith [sq_nonneg (P r - U r), sq_nonneg (Q r - W r),
    sq_nonneg (P r + U r), sq_nonneg (Q r + W r)]

theorem integrated_distance (h : Radial m E V P Q) (l : Localized P Q)
    (g : Radial m A S U W) (j : Localized U W) (c : ℝ) :
    IntegrableOn (discrepancy P Q U W c) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), discrepancy P Q U W c r) =
      weight P Q - 2 * c * overlap P Q U W + c ^ 2 * weight U W := by
  have eq : discrepancy P Q U W c =
      fun r => density P Q r - 2 * c * paired P Q U W r + c ^ 2 * density U W r := by
    funext r
    unfold discrepancy density paired
    ring
  rw [eq]
  have k := (paired_integrable h l g j).integrable.const_mul (2 * c)
  have w := j.norm.integrable.const_mul (c ^ 2)
  have t : IntegrableOn (fun r => density P Q r - 2 * c * paired P Q U W r) (Ioi 0) :=
    l.norm.integrable.sub k
  refine ⟨t.integrable.add w, ?_⟩
  rw [integral_add t w, integral_sub l.norm k, integral_const_mul, integral_const_mul]
  rfl

theorem distance_to_line (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (g : Radial m A S U W) (w : Regular U W) (j : Localized U W) (c : ℝ) :
    weight P Q * (1 - fidelity P Q U W) ≤
      ∫ r in Ioi (0 : ℝ), discrepancy P Q U W c r := by
  have n := h.weight_pos d l
  have b := g.weight_pos w j
  rw [(integrated_distance h l g j c).2, fidelity]
  field_simp
  nlinarith only [sq_nonneg (overlap P Q U W - c * weight U W)]

theorem fidelity_range (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (g : Radial m A S U W) (w : Regular U W) (j : Localized U W) :
    0 ≤ fidelity P Q U W ∧ fidelity P Q U W ≤ 1 := by
  have n := h.weight_pos d l
  have b := g.weight_pos w j
  have z := (integrated_distance h l g j (overlap P Q U W / weight U W)).2
  have q : 0 ≤ ∫ r in Ioi (0 : ℝ),
      discrepancy P Q U W (overlap P Q U W / weight U W) r := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro r _
    unfold discrepancy
    positivity
  rw [z] at q
  rw [fidelity]
  refine ⟨by positivity, ?_⟩
  field_simp at q ⊢
  linarith

/-- The fidelity test distinguishes orthogonal amplitudes and agrees on
identical states. These are tests of the functional alone. -/
theorem fidelity_controls (P : ℝ → ℝ) (n : 0 < weight P 0) :
    fidelity P 0 P 0 = 1 ∧ fidelity P 0 0 P = 0 := by
  have e : overlap P 0 P 0 = weight P 0 := by simp [overlap, weight, paired, density, sq]
  rw [fidelity, e, fidelity]
  exact ⟨by rw [sq, div_self (by positivity)], by simp [overlap, paired]⟩

end Zitter.BoundElectron
