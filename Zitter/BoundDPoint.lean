/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundDCoulomb

/-!
# Exact positive-index Dirac parameters for a point nucleus
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

def nodalC (k u : ℝ) := u * (u + k) / (u + (k + 1))

def nodalB (k z g u : ℝ) := z * nodalC k u / (g + k)

/-- g and u are the positive indicial root and the Coulomb denominator.
These parameters give a closed form for the first state at every
positive Dirac index k. -/
theorem nodal_point (hk : 1 ≤ k) (hz : 0 < z) (hg : 0 < g) (hu : 0 < u)
    (a : g ^ 2 = k ^ 2 - z ^ 2) (d : u ^ 2 = k ^ 2 + 1 + 2 * g) :
    let e := (g + 1) / u
    let v := z / u
    let s := z / (u + g + 1)
    let b := nodalB k z g u
    let c := nodalC k u
    Channel k 1 e (point z) (dUpper g v b) (dSmall g v s c) ∧
    Regular (dUpper g v b) (dSmall g v s c) ∧
      ∀ x, 0 < x → 0 < dUpper g v b x := by
  intro e v s b c
  have kp : 0 < k := zero_lt_one.trans_le hk
  have w : z * s = u - g - 1 := by
    unfold s
    field_simp
    linear_combination a - d
  have f : (g + k) * b = z * c := mul_div_cancel₀ _ (by positivity : g + k ≠ 0)
  have j : (k - g) * c = z * b := by
    apply mul_left_cancel₀ (by positivity : g + k ≠ 0)
    rw [mul_left_comm _ z, f]
    linear_combination -c * a
  have y : 0 < b := by unfold b nodalB nodalC; positivity
  refine ⟨nodal_channel hk _ _ _ _ _ _ _ f j ?_ ?_ ?_ ?_, nodal_regular hg (div_pos hz hu) y _ _⟩
  · unfold v e s
    field_simp
    ring
  · unfold v e
    rw [div_mul_eq_mul_div, w]
    field_simp
    ring
  · unfold v e
    rw [w, div_mul_eq_mul_div, ← j]
    unfold c nodalC
    field_simp
    ring
  apply mul_left_cancel₀ hz.ne'
  rw [mul_add, mul_left_comm z (g + 1 - k), w, mul_add, mul_left_comm z (e - 1), ← j]
  unfold v e
  rw [← mul_assoc z, ← mul_div_assoc, ← sq z, show z ^ 2 = k ^ 2 - g ^ 2 by linarith only [a]]
  unfold c nodalC
  field_simp
  linear_combination d

def dC (u : ℝ) := u * (u + 2) / (u + 3)

def dB (z g u : ℝ) := z * dC u / (g + 2)

/-- g and u are the positive indicial root and the Coulomb denominator.
The parameter letters here are local to the two d levels. -/
theorem d_point (hz : 0 < z) (hg : 1 < g) (hu : 0 < u)
    (a : g ^ 2 = 4 - z ^ 2) (d : u ^ 2 = 5 + 2 * g) :
    let e := (g + 1) / u
    let v := z / u
    let s := z / (u + g + 1)
    let b := dB z g u
    let c := dC u
    Channel 2 1 e (point z) (dUpper g v b) (dSmall g v s c) ∧
    Regular (dUpper g v b) (dSmall g v s c) ∧
      (∀ x, 0 < x → 0 < dUpper g v b x) ∧
      Tendsto (fun x => dUpper g v b x ^ 2 / x) (𝓝[>] 0) (𝓝 0) := by
  intro e v s b c
  have y : 0 < b := by unfold b dB dC; have := zero_lt_one.trans hg; positivity
  refine ⟨?_, d_regular hg (div_pos hz hu) y _ _⟩
  have q := (nodal_point (k := 2) (by norm_num) hz (zero_lt_one.trans hg) hu
    (by linarith only [a]) (by linarith only [d])).1
  simpa only [e, v, s, b, c, nodalB, nodalC, dB, dC, show (2 : ℝ) + 1 = 3 by norm_num]
    using q

end Zitter.BoundElectron
