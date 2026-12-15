/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfLineRate

/-!
# Signed travel as a function of time

For a nonzero mass, the quadrature component of the local
oscillation divided by twice the mass is an antiderivative of
the signed speed. For zero mass the speed is constant.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

variable {σ γ : ℝ → Spacetime} {s : ℝ}

/-- A primitive of the signed speed. Only differences are distances
along the oriented line. The zero-mass rule is linear in time. -/
def massArc (u : ℂ) (m s : ℝ) : ℝ :=
  if m = 0 then u.re*s else (massTurn u m s).im / (2*m)

theorem massArc_examples (u : ℂ) (s : ℝ) :
    massArc u 0 s = u.re*s ∧ massArc 0 1 s = 0 ∧ massArc 1 1 (π/4) = 1/2 := by
  simp [massArc, (massTurn_examples 1 s).1, (massTurn_examples 1 s).2.2]

theorem massTurn_add (z : ℂ) (m s r : ℝ) :
    massTurn z m (s+r) = massTurn z m s * Complex.exp (↑(2*m*r) * Complex.I) := by
  rw [massTurn, massTurn, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc z]

theorem massTurn_quarter (hm : m ≠ 0) (z : ℂ) (s : ℝ) :
    massTurn z m (s + π/(4*m)) = massTurn z m s * Complex.I := by
  rw [massTurn_add, show 2*m*(π/(4*m)) = π/2 by field_simp; ring,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

theorem massTurn_half (hm : m ≠ 0) (z : ℂ) (s : ℝ) :
    massTurn z m (s + π/(2*m)) = -massTurn z m s := by
  rw [massTurn_add, show 2*m*(π/(2*m)) = π by field_simp, Complex.exp_pi_mul_I, mul_neg_one]

theorem massTurn_periodic (hm : m ≠ 0) (z : ℂ) :
    Function.Periodic (massTurn z m) (π/m) := by
  intro t
  rw [massTurn_add, show 2*m*(π/m) = 2*π by field_simp, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]

theorem massArc_periodic (hm : m ≠ 0) (z : ℂ) :
    Function.Periodic (massArc z m) (π/m) := by
  intro t
  simp only [massArc, ite_eq_right hm, massTurn_periodic hm z t]

theorem massTurn_diff (z : ℂ) (m s : ℝ) :
    HasDerivAt (massTurn z m) (↑(2*m) * Complex.I * massTurn z m s) s := by
  have h := ((((hasDerivAt_id' s).ofReal_comp.const_mul (↑(2*m) : ℂ)).mul_const
    Complex.I).cexp).const_mul z
  convert h using 1
  · funext r
    rw [massTurn, Complex.ofReal_mul]
  rw [massTurn, Complex.ofReal_mul (2*m), Complex.ofReal_one]
  ring

theorem massTurn_im (z : ℂ) (m s : ℝ) :
    HasDerivAt (fun t => (massTurn z m t).im) (2*m*(massTurn z m s).re) s := by
  have e := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (massTurn_diff z m s)
  convert e using 1
  · rfl
  simp [Complex.mul_re, Complex.mul_im]

theorem massArc_diff (z : ℂ) (m s : ℝ) :
    HasDerivAt (massArc z m) (massTurn z m s).re s := by
  unfold massArc
  by_cases hm : m = 0
  · subst m
    simpa [massTurn] using (hasDerivAt_id' s).const_mul z.re
  have d := (massTurn_im z m s).div_const (2*m)
  rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hm)] at d
  simpa only [ite_eq_right hm] using d

theorem massArc_bound (hm : 0 < m) (z : ℂ) (s : ℝ) :
    |massArc z m s| ≤ ‖z‖ / (2*m) := by
  rw [massArc, ite_eq_right hm.ne', abs_div, abs_of_pos (by positivity : 0 < 2*m)]
  exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans_eq (massTurn_norm _ _ _))
    (by positivity)

theorem massTurn_extreme (hz : ‖z‖ ≤ 1) (e : (massTurn z m s).re ^ 2 = 1) :
    ‖z‖ = 1 ∧ (massTurn z m s).im = 0 := by
  have k := congrArg (fun r : ℝ => r^2) (massTurn_norm z m s)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at k
  constructor <;> nlinarith [norm_nonneg z, sq_nonneg (massTurn z m s).im]

theorem massTurn_no_null (hm : m ≠ 0) (hz : ‖z‖ ≤ 1) (s : ℝ) :
    ¬∀ᶠ t in 𝓝 s, (massTurn z m t).re ^ 2 = 1 := by
  intro h
  have d : HasDerivAt (fun t => (massTurn z m t).im) 0 s :=
    (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      (h.mono fun _ ht => (massTurn_extreme hz ht).2)
  have a := (massTurn_im z m s).unique d
  have b := (mul_eq_zero.mp a).resolve_left (mul_ne_zero two_ne_zero hm)
  simpa [b] using h.self_of_nhds

end Zitter.SelfField
