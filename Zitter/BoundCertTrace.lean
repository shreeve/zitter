/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertDefect

/-!
# Local angle charts for an arbitrary radial branch
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


/-- A local angle of (P, z Q) modulo pi. The derivative and the
double angle are independent of the choice of branch. -/
structure PhaseTrace (P Q H : ℝ → ℝ) (z x : ℝ) : Prop where
  size : 0 < P x ^ 2 + (z * Q x) ^ 2
  step : ∀ {a b}, HasDerivAt P a x → HasDerivAt Q b x →
    HasDerivAt H ((P x * (z * b) - a * (z * Q x)) / (P x ^ 2 + (z * Q x) ^ 2)) x
  double : ∀ c, (1 - cos (2 * H x) + c * sin (2 * H x)) * (P x ^ 2 + (z * Q x) ^ 2) =
      2 * (z * Q x) * (z * Q x + c * P x)

def localAngle (P Q : ℝ → ℝ) (z x : ℝ) := chart (P x) (z * Q x)

theorem local_trace (i : P x ≠ 0 ∨ 0 < z * Q x) :
    PhaseTrace P Q (localAngle P Q z) z x :=
  ⟨chart_size i,fun p q => chart_deriv p (q.const_mul z) i,chart_double i⟩

theorem PhaseTrace.congr (t : PhaseTrace P Q H z x) (h : F =ᶠ[𝓝 x] H) :
    PhaseTrace P Q F z x := by
  refine ⟨t.size,fun p q => (t.step p q).congr_of_eventuallyEq h,fun c => ?_⟩
  rw [h.eq_of_nhds]
  exact t.double c

theorem PhaseTrace.advance (t : PhaseTrace (-P) (-Q) H z x) :
    PhaseTrace P Q (fun r => π + H r) z x := by
  refine ⟨by simpa using t.size,?_,fun c => ?_⟩
  · intro a b p q
    simpa using (t.step p.neg q.neg).const_add π
  have i := t.double c
  simp only [Pi.neg_apply,mul_neg,neg_sq] at i
  rw [show 2 * (π + H x) = 2 * H x + 2 * π by ring,cos_add_two_pi,sin_add_two_pi,i]
  ring

theorem local_jump (h : P x < 0) :
    localAngle P Q z x = π + localAngle (-P) (-Q) z x := by
  unfold localAngle
  rw [chart_left h,Pi.neg_apply,Pi.neg_apply,chart_right (neg_pos.mpr h),mul_neg,
    neg_div_neg_eq]

end Zitter.BoundElectron.Parity
