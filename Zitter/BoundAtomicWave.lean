/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundStretchedNorm

/-!
# The boundary condition expressed by finite three-dimensional norms
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

variable {z k : ℝ} {ψ : Position → Column}

/-- Nonzero finite probability and finite Coulomb integral. In the
Bochner integral convention positivity also entails integrability.
The next two theorems give the equivalent conventional formulation. -/
def AtomicWave (ψ : Position → Column) : Prop :=
  0 < probability ψ ∧ 0 < ∫ x, waveCurrent (ψ x) 0 / ‖x‖

theorem AtomicWave.finite (h : AtomicWave ψ) :
    Integrable (fun x => waveCurrent (ψ x) 0) ∧
    Integrable (fun x => waveCurrent (ψ x) 0 / ‖x‖) :=
  ⟨Integrable.of_integral_ne_zero h.1.ne',Integrable.of_integral_ne_zero h.2.ne'⟩

theorem atomic_iff :
    AtomicWave ψ ↔ 0 < probability ψ ∧ Integrable (fun x => waveCurrent (ψ x) 0 / ‖x‖) := by
  refine ⟨fun h => ⟨h.1,h.finite.2⟩, ?_⟩
  rintro ⟨i,j⟩
  have p (x : Position) : 0 ≤ waveCurrent (ψ x) 0 := by
    change 0 ≤ (star (ψ x) ⬝ᵥ ψ x).re
    rw [dotProduct, Complex.re_sum]
    apply Finset.sum_nonneg
    intro t _
    simp [Complex.mul_re]
    nlinarith [sq_nonneg (ψ x t).re,sq_nonneg (ψ x t).im]
  have a := (integral_pos_iff_support_of_nonneg p
    (Integrable.of_integral_ne_zero i.ne')).mp i
  refine ⟨i,(integral_pos_iff_support_of_nonneg (fun x => div_nonneg (p x) (norm_nonneg x))
    j).mpr ?_⟩
  apply lt_of_lt_of_le a
  apply measure_mono_ae
  filter_upwards [show ∀ᵐ x : Position, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
  exact fun t => div_ne_zero t (norm_ne_zero_iff.mpr hx)

theorem not_zero_atomic : ¬ AtomicWave (fun _ => 0) := by
  intro h
  have t := h.1
  simp [probability,waveCurrent] at t

theorem stretched_atomic (l : ℕ) (flip : Bool) :
    AtomicWave (stretched l flip P Q) ↔ 0 < weight P Q ∧
      0 < ∫ r in Ioi (0 : ℝ), density P Q r / r := by
  obtain ⟨a,b⟩ := stretched_probability l flip P Q
  rw [AtomicWave, a, b, mul_pos_iff_of_pos_left (angularNorm_pos l),
    mul_pos_iff_of_pos_left (angularNorm_pos l)]

theorem Channel.atomic (h : Channel k 1 E V P Q) (b : Regular P Q)
    (hz : 0 < z) (hu : z < 1) (he : |E| < 1)
    (w : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0) :
    0 < weight P Q ∧ 0 < ∫ r in Ioi (0 : ℝ), density P Q r / r := by
  obtain ⟨_,j,p⟩ := (h.finite_iff hz hu he w).mp b
  obtain ⟨r,hr,hn⟩ := b.live
  have hp : 0 < density P Q r := by
    unfold density
    rcases hn with hp | hq
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hq)
  refine ⟨p,(integral_pos_iff_support_of_nonneg_ae ?_ j).mpr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_Ioi.mp hx).le
  rw [Measure.restrict_apply' measurableSet_Ioi]
  apply Measure.measure_pos_of_mem_nhds volume (x := r)
  exact inter_mem (((h.density_step hr).continuousAt.div continuousAt_id hr.ne').eventually_ne
    (div_pos hp hr).ne') (lt_mem_nhds hr)

theorem Channel.from_atomic (h : Channel k 1 E V P Q)
    (a : 0 < weight P Q ∧ 0 < ∫ r in Ioi (0 : ℝ), density P Q r / r) : Regular P Q :=
  h.regularity (Integrable.of_integral_ne_zero a.1.ne') (Integrable.of_integral_ne_zero a.2.ne') a.1

end Zitter.BoundElectron
