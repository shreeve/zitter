/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfRaise

/-!
# Products of linear factors

A list of complex pairs specifies a homogeneous polynomial given
as a product of linear forms. Repeated roots and vanishing factors
are allowed. Normalization is a separate step.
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

variable {L : List (ℂ × ℂ)}

/-- The phase weight of a product is the length of its list. -/
def hopfProduct (L : List (ℂ × ℂ)) (x : Spacetime) : ℂ :=
  (L.map fun c => hopfLinear c.1 c.2 x).prod

theorem hopfProduct_nil (x : Spacetime) : hopfProduct [] x = 1 := rfl

theorem hopfProduct_cons (p : ℂ × ℂ) (L : List (ℂ × ℂ)) (x : Spacetime) :
    hopfProduct (p :: L) x = hopfLinear p.1 p.2 x * hopfProduct L x := by
  simp [hopfProduct]

theorem hopfProduct_U (k : ℕ) (x : Spacetime) :
    hopfProduct (List.replicate k (1,0)) x = hopfU x ^ k := by
  induction k with
  | zero => simp [hopfProduct]
  | succ k ih =>
    rw [List.replicate_succ, hopfProduct_cons, ih, pow_succ', hopfLinear_U]

theorem hopfProduct_examples (x : Spacetime) :
    hopfProduct [] x ≠ 0 ∧ hopfProduct [(0,0)] x = 0 := by
  simp [hopfProduct, hopfLinear]

theorem hopfProduct_smooth (L : List (ℂ × ℂ)) : ContDiff ℝ 2 (hopfProduct L) := by
  induction L with
  | nil => exact contDiff_const
  | cons p L ih =>
    rw [funext (hopfProduct_cons p L)]
    exact (hopfLinear_smooth p.1 p.2).mul ih

theorem hopfLinear_static (a b : ℂ) (t r : ℝ) (y : Space) :
    hopfLinear a b (slice t y) = hopfLinear a b (slice r y) := rfl

theorem hopfProduct_static (L : List (ℂ × ℂ)) (t r : ℝ) (y : Space) :
    hopfProduct L (slice t y) = hopfProduct L (slice r y) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [hopfProduct_cons, hopfProduct_cons, hopfLinear_static _ _ t r, ih]

theorem hopfProduct_time (L : List (ℂ × ℂ)) (x : Spacetime) :
    firstD (hopfProduct L) 0 x = 0 := by
  have h := first_line ((hopfProduct_smooth L).differentiable (by decide)) x 0
  apply h.unique
  apply (hasDerivAt_const (0:ℝ) (hopfProduct L x)).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  let z := x + s • basis 0
  have e := hopfProduct_static L (z 0) (x 0) (fun i => z i.succ)
  rw [slice_space] at e
  have k : (fun i : Fin 3 => z i.succ) = fun i => x i.succ := by
    funext i
    simp [z, basis]
  rw [k, slice_space] at e
  exact e

/-- The product remains bounded for any finite list of coefficients. -/
theorem hopfProduct_bounded (L : List (ℂ × ℂ)) :
    ∃ b : ℝ, ∀ x, ‖hopfProduct L x‖ ≤ b := by
  have h (p : ℂ × ℂ) (x : Spacetime) : ‖hopfLinear p.1 p.2 x‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    unfold hopfLinear
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have u : ‖hopfU x‖ ≤ 1 := by nlinarith [hopf_coordinates x, sq_nonneg ‖hopfV x‖]
    have v : ‖hopfV x‖ ≤ 1 := by nlinarith [hopf_coordinates x, sq_nonneg ‖hopfU x‖]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) u)
      (mul_le_of_le_one_right (norm_nonneg _) v)
  induction L with
  | nil => exact ⟨1, fun _ => norm_one.le⟩
  | cons p L ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨(‖p.1‖ + ‖p.2‖) * b, fun x => ?_⟩
    rw [hopfProduct_cons, norm_mul]
    exact mul_le_mul (h p x) (hb x) (norm_nonneg _) (by positivity)

end Zitter.SelfField
