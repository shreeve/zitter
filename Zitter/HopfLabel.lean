/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FlashReturn

/-!
# A projective label for every Hopf fibre

The third axis needs a distinct label from the ratio zero.
Equality can be tested with a determinant, so a path that
crosses that axis needs no special interpretation.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {x y : Spacetime} {s u r : ℝ} {z : ℂ}

/-- Fibre label, including the point at infinity of the projective
line. The third axis is none, while the circle with η = 0 is some 0. -/
def hopfLabel (x : Spacetime) : Option ℂ :=
  if hopfU x = 0 then none else some (hopfRatio x)

theorem hopfLabel_examples :
    hopfLabel 0 = none ∧ hopfLabel (basis 1) = some 0 ∧
    hopfLabel (basis 1) = hopfLabel (basis 2) ∧ hopfLabel 0 ≠ hopfLabel (basis 1) := by
  obtain ⟨p,_,a,b,_⟩ := hopf_coordinate_examples
  have e : hopfU (basis 2) = Complex.I ∧ hopfV (basis 2) = 0 := by
    constructor <;> apply Complex.ext <;> norm_num [hopfU,hopfV,lossDen,basis]
  simp [hopfLabel,hopfRatio,p,a,b,e]

theorem hopf_axis_ne (h : hopfU x = 0) : hopfV x ≠ 0 :=
  norm_ne_zero_iff.mp ((hopfV_axis h).trans_ne one_ne_zero)

theorem hopfLabel_det :
    hopfLabel y = hopfLabel x ↔ hopfV y * hopfU x = hopfV x * hopfU y := by
  by_cases a : hopfU x = 0
  · simp [hopfLabel,a,hopf_axis_ne a,eq_comm]
  by_cases b : hopfU y = 0
  · simp [hopfLabel,a,b,hopf_axis_ne b]
  simp [hopfLabel,a,b,hopfRatio,div_eq_div_iff b a]

theorem hopfLabel_phase :
    hopfLabel y = hopfLabel x ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ hopfU y = z * hopfU x ∧ hopfV y = z * hopfV x := by
  rw [hopfLabel_det]
  constructor
  · intro e
    by_cases a : hopfU x = 0
    · have b : hopfU y = 0 := by
        rw [a,mul_zero,eq_comm] at e
        exact (mul_eq_zero.mp e).resolve_left (hopf_axis_ne a)
      exact ⟨hopfV y / hopfV x,by rw [norm_div,hopfV_axis a,hopfV_axis b,div_one],
        by rw [a,b,mul_zero],(div_mul_cancel₀ _ (hopf_axis_ne a)).symm⟩
    let z := hopfU y / hopfU x
    have p : hopfU y = z * hopfU x := (div_mul_cancel₀ _ a).symm
    have q : hopfV y = z * hopfV x := by
      unfold z
      rw [div_mul_eq_mul_div,eq_div_iff a,mul_comm (hopfU y)]
      exact e
    refine ⟨z,?_,p,q⟩
    have k := hopf_coordinates y
    rw [p,q,norm_mul,norm_mul,mul_pow,mul_pow,← mul_add,hopf_coordinates,mul_one] at k
    nlinarith [norm_nonneg z]
  rintro ⟨z,_,a,b⟩
  rw [a,b]
  ring

theorem hopfLabel_space (r : ℝ) (h : ∀ i : Fin 3, y i.succ = x i.succ) :
    hopfLabel (r • y) = hopfLabel (r • x) := by
  have a : y 1 = x 1 := h 0
  have b : y 2 = x 2 := h 1
  have c : y 3 = x 3 := h 2
  simp only [hopfLabel_det,hopfU,hopfV,lossDen,Pi.smul_apply,a,b,c]

theorem scaled_label_return (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (path : NullTrack ψ γ) (gap : s < u)
    (same : hopfLabel (r • γ u) = hopfLabel (r • γ s)) :
    ∃ n : ℕ, 0 < n ∧ u - s = n * (π / m) := by
  obtain ⟨z,h,a,b⟩ := hopfLabel_phase.mp same
  exact scaled_fibre_return hr hm eq hψ zero charge path.1.continuous path.2 gap h a b

/-- Even one earlier return to the same fibre is impossible.
At one full phase cycle this track returns to the same position. -/
theorem repeating_first_return (hr : 0 < r) (hm : 0 < m)
    (eq : DiracMatrixA m 1 q (dilatePotential r (hopfPotential q g)) ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (dilatePotential r (hopfPotential q g)) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (path : RepeatingTrack m ψ γ) (s : ℝ) :
    IsLeast {T : ℝ | 0 < T ∧ hopfLabel (r • γ (s+T)) = hopfLabel (r • γ s)} (π/m) ∧
    IsLeast {T : ℝ | 0 < T ∧ ∀ i : Fin 3, γ (s+T) i.succ = γ s i.succ} (π/m) := by
  have p := div_pos pi_pos hm
  have e (T : ℝ) (ht : 0 < T) (h : hopfLabel (r • γ (s+T)) = hopfLabel (r • γ s)) :
      π/m ≤ T := by
    obtain ⟨n,hk,a⟩ := scaled_label_return hr hm eq hψ zero charge path.track
      (lt_add_of_pos_right _ ht) h
    rw [add_sub_cancel_left] at a
    exact a.symm ▸ le_mul_of_one_le_left p.le (show (1:ℝ) ≤ n by exact_mod_cast hk)
  exact ⟨⟨⟨p,hopfLabel_space r (path.period s)⟩,fun T h => e T h.1 h.2⟩,
    ⟨⟨p,path.period s⟩,fun T h => e T h.1 (hopfLabel_space r h.2)⟩⟩

end Zitter.SelfField
