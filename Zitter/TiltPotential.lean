/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.TiltWave

/-!
# An inverse example with different magnetic fields

The electric field is zero. At nonzero amplitude ratio a single
magnetic measurement distinguishes the masses of a fixed wave.
When the ratio tends to one, holding a nonzero mass fixed costs
an unbounded field at the origin. The prescribed fields do not
satisfy Gauss's law with the wave as their source.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {r s d : ℝ}

/-- A constant multiple of the current direction added to the
Loss--Yau potential. The parameter d specifies the shift in qA. -/
def tiltPotential (q r d : ℝ) (x : Spacetime) : Spacetime :=
  lossPotential q x + (d/q) • tiltVector r x

theorem tiltPotential_smooth (hq : q ≠ 0) (r d : ℝ) : ContDiff ℝ 2 (tiltPotential q r d) := by
  have n : ContDiff ℝ 2 hopfUnit :=
    (lossDen_smooth.inv fun y => (lossDen_pos y).ne').smul lossAxis_smooth
  have h : ContDiff ℝ 2 (tiltVector r) := contDiff_const.sub (n.const_smul _)
  exact (lossPotential_smooth hq).add (h.const_smul _)

theorem tiltPotential_shift (hq : q ≠ 0) (r d : ℝ) (y : Spacetime) :
    q • tiltPotential q r d y = q • lossPotential q y + d • tiltVector r y := by
  rw [tiltPotential, smul_add, smul_smul, mul_div_cancel₀ _ hq]

theorem tiltPotential_dirac (hq : q ≠ 0) (r d : ℝ) :
    DiracMatrixA ((r ^ 2 - 1) * d) 1 q (tiltPotential q r d) (tiltWave r) :=
  (tiltWave_inverse hq).mpr fun y => ⟨d, tiltPotential_shift hq r d y, rfl⟩

/-- Off the two lightlike ratios this is the only possible
potential, for a given mass and fixed nonzero charge. -/
theorem tiltPotential_iff (hq : q ≠ 0) (hr : r ^ 2 ≠ 1) :
    DiracMatrixA m 1 q a (tiltWave r) ↔ a = tiltPotential q r (m/(r ^ 2 - 1)) := by
  have h := sub_ne_zero.mpr hr
  constructor
  · intro e
    funext y
    obtain ⟨d, f, g⟩ := (tiltWave_inverse hq).mp e y
    apply smul_right_injective _ hq
    dsimp only
    rw [tiltPotential_shift hq, g, mul_div_cancel_left₀ _ h, f]
  · rintro rfl
    have e := tiltPotential_dirac hq r (m/(r ^ 2 - 1))
    rwa [mul_div_cancel₀ _ h] at e

theorem tiltPotential_examples (hq : q ≠ 0) (r : ℝ) :
    tiltPotential q r 0 = lossPotential q ∧ tiltPotential q r 1 ≠ lossPotential q := by
  constructor
  · funext y
    simp [tiltPotential]
  · intro z
    have e := tiltPotential_shift hq r 1 0
    rw [z, one_smul, left_eq_add] at e
    have v := tiltVector_zero r 0
    rw [e] at v
    exact (ne_of_gt (by positivity : 0 < 1 + r ^ 2)) v.symm

/-- The spatial potential is a scalar multiple of the original
one, even away from the origin. -/
theorem tiltPotential_form (hq : q ≠ 0) (r d : ℝ) (y : Spacetime) :
    tiltPotential q r d y = (d/q*(1 + r ^ 2)) • basis 0 +
      (1 - 2*r*d/3 * lossDen y) • lossPotential q y := by
  have p := lossDen_pos y
  rw [tiltPotential, tiltVector, hopfUnit, lossPotential]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem tiltPotential_magnetic (hq : q ≠ 0) (r d : ℝ) :
    q * strength (tiltPotential q r d) 1 2 0 = -12 + 8*r*d := by
  have g (i : Fin 4) : HasDerivAt (fun s : ℝ => lossDen (0 + s • basis i)) 0 0 := by
    have a := loss_coordinate_line 0 i
    have b := ((((a 1).pow 2).add ((a 2).pow 2)).add ((a 3).pow 2)).const_add 1
    simpa only [zero_smul, add_zero, Pi.zero_apply, Nat.reduceSub, pow_one, mul_zero, zero_mul]
      using! b
  have e (i : Fin 4) : firstD (tiltPotential q r d) i 0 =
      (1 - 2*r*d/3) • firstD (lossPotential q) i 0 := by
    apply (first_line ((tiltPotential_smooth hq r d).differentiable (by decide)) 0 i).unique
    simp_rw [tiltPotential_form hq r d]
    have k := ((((g i).const_mul (2*r*d/3)).const_sub 1).smul
      (first_line ((lossPotential_smooth hq).differentiable (by decide)) 0 i)).const_add
        ((d/q*(1 + r ^ 2)) • basis 0)
    simpa [lossDen] using k
  have f := (loss_magnetic hq 0).2.2
  simp only [lossDen, lossAxis, Pi.zero_apply, Matrix.cons_val] at f
  have t : strength (tiltPotential q r d) 1 2 0 =
      (1 - 2*r*d/3) * strength (lossPotential q) 1 2 0 := by
    rw [strength, strength, e, e]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [t, f]
  norm_num
  field_simp
  ring

/-- Given the wave with ratio r, one component of the prescribed
field at the center fixes m for r ≠ 0. At r = 0 both sides vanish. -/
theorem tilt_field_mass (hq : q ≠ 0) (eq : DiracMatrixA m 1 q a (tiltWave r)) :
    8 * r * m = (r ^ 2 - 1) * (q * strength a 1 2 0 + 12) := by
  by_cases h : r ^ 2 = 1
  · obtain ⟨d, _, k⟩ := (tiltWave_inverse hq).mp eq 0
    rw [k, h, sub_self, zero_mul, mul_zero, zero_mul]
  rw [(tiltPotential_iff hq h).mp eq, tiltPotential_magnetic hq]
  have nz := sub_ne_zero.mpr h
  field_simp
  ring

/-- With a sequence of ratios approaching equal weights the field
cannot stay bounded at the origin for a fixed nonzero mass. -/
theorem tilt_field_escape (hq : q ≠ 0) (hm : m ≠ 0)
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 1))
    {A : ℕ → Pot} (eq : ∀ i, DiracMatrixA m 1 q (A i) (tiltWave (z i))) :
    Tendsto (fun i => |strength (A i) 1 2 0|) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  have l : Tendsto (fun i => |8 * z i * m|) atTop (𝓝 |8 * 1 * m|) :=
    ((hz.const_mul 8).mul_const m).abs
  have g : Tendsto (fun i => |z i ^ 2 - 1| * (|q| * R + 12)) atTop (𝓝 0) := by
    simpa using (((hz.pow 2).sub_const 1).abs.mul_const (|q| * R + 12))
  filter_upwards [g.eventually_lt l (by positivity)] with i hi
  by_contra! h
  have b : |q * strength (A i) 1 2 0 + 12| ≤ |q| * R + 12 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos (by norm_num : 0 < (12 : ℝ))]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h.le (abs_nonneg _)) _
  rw [tilt_field_mass hq (eq i), abs_mul] at hi
  exact hi.not_ge (mul_le_mul_of_nonneg_left b (abs_nonneg _))

end Zitter.SelfField
