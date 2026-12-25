/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundHorizontal
import Zitter.BoundStretchedResidual

/-!
# Separation in both directions for the stretched states of every angular channel
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle SelfField
open scoped NNReal

variable {m E e v p q r : ℝ} {P Q V : ℝ → ℝ} {x : Position} {l : ℕ}

/-- Cartesian equation if and only if both ordinary radial equations.
The factor in the potential is already the potential energy. -/
theorem eigen_stretched_iff (flip : Bool) :
    Eigen m E V (stretched l flip P Q) ↔
      Channel (-((l : ℝ) + 1)) (signedMass flip m) E V P Q := by
  constructor
  · intro h
    have a (r : ℝ) (hr : 0 < r) :
        HasDerivAt P (-(-((l : ℝ) + 1)) * P r / r - (signedMass flip m + E - V r) * Q r) r ∧
        HasDerivAt Q ((E - signedMass flip m - V r) * P r + -((l : ℝ)+1) * Q r / r) r := by
      obtain ⟨hp,hq⟩ := h.stretched_diff hr
      have hx : 0 < ‖r • axis 0‖ := by rw [horizontal_norm hr]; exact hr
      obtain ⟨D,hd,he⟩ := h (r • axis 0) hx
      have eq : D = stretchedJet l flip P Q (r • axis 0) (deriv P r) (deriv Q r) :=
        funext fun i => (hd i).unique (stretched_deriv l flip hx
          (by rw [horizontal_norm hr]; exact hp.hasDerivAt)
          (by rw [horizontal_norm hr]; exact hq.hasDerivAt) i)
      rw [eq,← sub_eq_zero,stretched_residual l flip m E _ _ _ P Q hx,winding_horizontal l hr,
        one_smul,horizontal_norm hr] at he
      have o := pole_independent flip hr he
      rw [neg_neg,neg_mul,neg_div,← sub_eq_add_neg]
      exact ⟨hp.hasDerivAt.congr_deriv (sub_eq_zero.mp
        ((div_eq_zero_iff.mp o.2).resolve_right (pow_ne_zero _ hr.ne'))),
        hq.hasDerivAt.congr_deriv (sub_eq_zero.mp ((div_eq_zero_iff.mp o.1).resolve_right hr.ne'))⟩
    exact ⟨Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) l]),
      fun r hr => (a r hr).1, fun r hr => (a r hr).2⟩
  intro h x hx
  refine ⟨_,stretched_deriv l flip hx (h.upper _ hx) (h.lower _ hx),sub_eq_zero.mp ?_⟩
  rw [stretched_residual l flip m E _ _ _ P Q hx]
  rw [neg_neg,neg_mul,neg_div,← sub_eq_add_neg]
  simp

theorem eigen_negative :
    Eigen m E V (stretched l false P Q) ↔ Channel (-((l : ℝ) + 1)) m E V P Q :=
  eigen_stretched_iff false

theorem channel_flip (k : ℝ) :
    Channel (-k) (-m) E V Q (-P) ↔ Channel k m E V P Q := by
  constructor
  · intro h
    refine ⟨?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases h.index with i|i <;> [right;left] <;> linarith
    · have d := (h.lower r hr).neg
      rw [neg_neg] at d
      exact d.congr_deriv (by simp only [Pi.neg_apply]; ring)
    exact (h.upper r hr).congr_deriv (by simp only [Pi.neg_apply]; ring)
  intro h
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_⟩
  · rcases h.index with i|i <;> [right;left] <;> linarith
  · exact (h.lower r hr).congr_deriv (by simp only [Pi.neg_apply]; ring)
  exact (h.upper r hr).neg.congr_deriv (by simp only [Pi.neg_apply]; ring)

/-- The positive-index member uses the lower block as its constant column.
The sign in -P is fixed by the two Cartesian equations. -/
theorem eigen_positive :
    Eigen m E V (stretched l true Q (-P)) ↔ Channel ((l : ℝ) + 1) m E V P Q :=
  (eigen_stretched_iff true).trans (channel_flip _)

end Zitter.BoundElectron
