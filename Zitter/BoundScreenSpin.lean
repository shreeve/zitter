/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenDistance

/-!
# A bound on the Coulomb partner's rate of rotation
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem nodal_angle_constant (hk : 1 ≤ k) (hp : 0 < u) (hl : u < k + 1) :
    (k + 1 / 2) * u * (u + k - 1) ≤ 2 * k * (k + 1) * nodalC k u := by
  have kp := zero_lt_one.trans_le hk
  rw [nodalC,← mul_div_assoc, le_div_iff₀ (by positivity)]
  have y := mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hl.le))
    (show 0 ≤ (2 * k + 1) * (u + k) + 1 by positivity)
  linarith only [y]

theorem nodal_screen_constants (hk : 1 ≤ k) (hq : 0 < q) (hg : 0 < g) (hp : 0 < u)
    (a : g ^ 2 = k ^ 2 - q ^ 2) (j : u ^ 2 = k ^ 2 + 1 + 2 * g) :
    let b := nodalB k q g u
    let c := nodalC k u
    let s := q / (u + g + 1)
    u < k + 1 ∧ (k + 1 / 2) * u * (s * b + c) ≤ (k + 1) * (b ^ 2 + c ^ 2) := by
  intro b c s
  have kp := zero_lt_one.trans_le hk
  have t : g < k := by nlinarith only [kp,a,sq_pos_of_pos hq]
  have l : u < k + 1 := by nlinarith only [kp,j,t]
  have cp : 0 < c := by unfold c nodalC; positivity
  have w : q * s = u - g - 1 := by
    unfold s
    field_simp
    linear_combination a - j
  have f : (g + k) * b = q * c := mul_div_cancel₀ _ (by positivity : g + k ≠ 0)
  have y : (k - g) * c = q * b := by
    apply mul_left_cancel₀ (by positivity : g + k ≠ 0)
    rw [mul_left_comm _ q,f]
    linear_combination -c * a
  have e : (g + k) * (b ^ 2 + c ^ 2) = 2 * k * c ^ 2 := by
    linear_combination b * f - c * y
  have d : (g + k) * (s * b + c) = (u + k - 1) * c := by
    linear_combination s * f + c * w
  refine ⟨l,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < g + k)
  rw [mul_left_comm _ ((k + 1 / 2) * u),d,mul_left_comm _ (k + 1),e]
  have r : (k + 1 / 2) * u * (u + k - 1) ≤ 2 * k * (k + 1) * c :=
    nodal_angle_constant hk hp l
  linarith only [mul_le_mul_of_nonneg_right r cp.le]

theorem nodal_screen_room (hg : 0 < g) (hp : 0 < u) (hl : u < k + 1)
    (e : (g + 1) / u < E) :
    let L := (k + 1) * E - g - 1 - (k + 1 / 2) * (E - (g + 1) / u)
    0 < L ∧ k + 1 ≤ (1 + L) * u := by
  intro L
  have r : k + 1 < (1 + L) * u := by
    unfold L
    rw [add_mul,sub_mul, mul_assoc (k + 1 / 2), sub_mul E,div_mul_cancel₀ _ hp.ne']
    linarith only [(div_lt_iff₀ hp).mp e,mul_pos hg (sub_pos.mpr hl)]
  exact ⟨pos_of_mul_pos_left (by linarith only [r,hl] : 0 < L * u) hp.le, r.le⟩

end Zitter.BoundElectron
