/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StrictVariance
import Zitter.TimeMomentum

/-!
# Mass bounds from kinetic time and energy data

Solve the strict variance inequality for the positive mass. Without
return, one can use the mean scalar. On return it can be eliminated.
The intervals are necessary conditions, and no existence of waves
through arbitrary points of the intervals is asserted.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}


private abbrev β₀ := CorrelationCircle.B
variable {c d : ℝ}

open Real
variable {s M E Ω F : ℝ}

theorem variance_mass_iff :
    (M - m*s)^2 < (1-s^2) * (Ω^2 - m^2) ↔
      (m - s*M)^2 < (1-s^2) * (Ω^2 - M^2) := by
  constructor <;> intro h <;> linarith only [h]

private theorem root_difference (hm : 0 < m) :
    (m - |E| * Ω / m)^2 + (1 - (E/m)^2) * (Ω^2 - m^2) = (Ω - |E|)^2 := by
  field_simp
  linear_combination (norm := ring) (Ω^2 - m^2) * sq_abs E

/-- The strict projection inequality with s = E/m, expressed
using a single squared distance. -/
theorem mass_distance_iff (hm : 0 < m) :
    F^2 < (1 - (E/m)^2) * (Ω^2 - m^2) ↔
      (m - |E| * Ω / m)^2 < (Ω - |E|)^2 - F^2 := by
  have h := root_difference (E := E) (Ω := Ω) hm
  constructor <;> intro j <;> linarith only [h, j]

private theorem between_roots {w b : ℝ} (hm : 0 < m) (hw : 0 ≤ w)
    (hb : 0 ≤ b) (ho : 0 ≤ Ω) (e : w ^ 2 = b ^ 2 + 4 * |E| * Ω) :
    (m - |E| * Ω / m)^2 < b^2 ↔ w - b < 2 * m ∧ 2 * m < w + b := by
  have sq : (m - |E| * Ω / m)^2 < b^2 ↔ -b < m - |E| * Ω / m ∧ m - |E| * Ω / m < b := by
    rw [← sq_abs (m - |E| * Ω / m), sq_lt_sq₀ (abs_nonneg _) hb, abs_lt]
  rw [sq]
  have order : b ≤ w := by
    apply le_of_sq_le_sq _ hw
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  constructor
  · rintro ⟨l, r⟩
    field_simp at l r
    constructor
    · apply sub_lt_iff_lt_add.mpr
      exact (sq_lt_sq₀ hw (by positivity)).mp (by linarith only [l, e])
    · rw [← sub_lt_iff_lt_add]
      exact lt_of_abs_lt (abs_lt_of_sq_lt_sq (by linarith only [r, e] :
        (2 * m-b)^2 < w^2) hw)
  rintro ⟨l, r⟩
  have a := pow_lt_pow_left₀ (sub_lt_iff_lt_add.mp l) hw (by decide : (2:ℕ) ≠ 0)
  have c : |2 * m - b| < w := abs_lt.mpr ⟨by linarith, by linarith⟩
  have d := pow_lt_pow_left₀ c (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at d
  constructor <;> field_simp <;> linarith only [e, a, d]

/-- An exact open interval for the algebraic test. This inversion
uses only aggregate measurements and an external unit of energy.
The interval has width √((Ω−|E|)²−F²) in the mass variable. -/
theorem mass_interval_iff (hm : 0 < m) (ho : 0 ≤ Ω)
    (hf : 0 ≤ F) (slack : |E| + F < Ω) :
    F^2 < (1 - (E/m)^2) * (Ω^2 - m^2) ↔
      √((Ω + |E|)^2 - F^2) - √((Ω - |E|)^2 - F^2) < 2 * m ∧
      2 * m < √((Ω + |E|)^2 - F^2) + √((Ω - |E|)^2 - F^2) := by
  rw [mass_distance_iff hm]
  have g : 0 < (Ω - |E|)^2 - F^2 :=
    sub_pos.mpr (pow_lt_pow_left₀ (by linarith : F < Ω - |E|) hf (by decide))
  have p : 0 ≤ (Ω + |E|)^2 - F^2 := by
    linarith only [g, mul_nonneg ho (abs_nonneg E)]
  have j := between_roots (E := E) hm (sqrt_nonneg ((Ω + |E|)^2 - F^2))
    (sqrt_nonneg ((Ω - |E|)^2 - F^2)) ho (by
      rw [Real.sq_sqrt p, Real.sq_sqrt g.le]
      ring)
  rwa [Real.sq_sqrt g.le] at j

end Zitter.SelfField
