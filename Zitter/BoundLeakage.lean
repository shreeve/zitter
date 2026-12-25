/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundBudget

/-!
# From magnetic readings to a weighted integral of the unmatched component
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {a b m E : ℝ} {V P Q : ℝ → ℝ}

theorem Radial.leakage_sum (h : Radial m E V P Q) (ha : 0 < a) (hu : a < 1)
    (i : ∀ {n : ℕ}, n ≤ 2 →
      IntegrableOn (fun r => invPower n r * density P Q r) (Ioi 0)) :
    let T := fun n => invMoment n (density P Q) - root a * invMoment n (balance P Q) -
      a * invMoment n (flow P Q)
    IntegrableOn (leakage m a P Q) (Ioi 0) ∧
    (1 + root a) * (∫ r in Ioi (0 : ℝ), leakage m a P Q r) =
      T 0 + root a / (m * a) * T 1 := by
  let U := fun (n : ℕ) r => invPower n r * (1 + root a) * across a P Q r ^ 2
  have j := h.integrated_defect ha hu (i (n := 0) (by decide))
  have k := h.integrated_defect ha hu (i (n := 1) (by decide))
  have l := k.1.integrable.const_mul (root a / (m * a))
  have eq : (fun r => (1 + root a) * leakage m a P Q r) =
      fun r => U 0 r + root a / (m * a) * U 1 r := by
    funext r
    simp only [leakage, U, invPower, pow_zero, inv_one, pow_one]
    ring
  have g : IntegrableOn (fun r => (1 + root a) * leakage m a P Q r) (Ioi 0) := by
    rw [eq]
    exact j.1.integrable.add l
  constructor
  · have hp : 0 < 1 + root a := by have := root_pos ha hu; positivity
    apply IntegrableOn.congr_fun (g.integrable.const_mul (1 + root a)⁻¹) _ measurableSet_Ioi
    exact fun _ _ => inv_mul_cancel_left₀ hp.ne' _
  · rw [← integral_const_mul, eq, integral_add j.1 l, integral_const_mul]
    exact congrArg₂ (· + ·) j.2 (congrArg (root a / (m * a) * ·) k.2)

theorem Radial.leakage_bound (h : Radial m E V P Q) (d : Regular P Q)
    (l : Localized P Q) (hm : 0 < m) (p : ∀ r, 0 < r → 0 < P r)
    (f : AntitoneOn (fraction P Q) (Ioi 0)) (ha : 0 < a) (hu : a < 1)
    (eq : betaMean P Q = root a) (hg : 1 / 2 < root a) :
    IntegrableOn (leakage m a P Q) (Ioi 0) ∧
    (1 + root a) * (∫ r in Ioi (0 : ℝ), leakage m a P Q r) ≤
      a ^ 2 * weight P Q - root a * (2 * root a - 1) / (2 * m ^ 2 * a) *
        invMoment 2 (flow P Q) := by
  have hb : 1 / 2 < betaMean P Q := by rw [eq]; exact hg
  have i {n : ℕ} (hn : n ≤ 2) := h.inverse_int d l hm p f hb hn
  have q {n : ℕ} (hn : n ≤ 2) := h.inverse_estimates d l p f ha hu eq (i hn)
  have t := h.leakage_sum (m := m) ha hu @i
  have v₀ : invMoment 0 (balance P Q) = root a * invMoment 0 (density P Q) := by
    rw [invMoment_zero, invMoment_zero, ← weight, ← h.mean_balance d l, eq]
  have v₁ := h.first_virial d l (i (by decide))
  have v₂ := h.second_virial d (h.core_boundary d l hm p f hb) (i (by decide)) (i (by decide))
  have q₂ := q (n := 2) (by decide)
  have w := deficit_ladder hm ha hg (by linarith [root_sq ha hu]) v₀ v₁ v₂
    (q (n := 1) (by decide)).1 q₂.1 q₂.2.1
  refine ⟨t.1, t.2.trans_le ?_⟩
  simpa only [invMoment_zero, weight] using w

end Zitter.BoundElectron
