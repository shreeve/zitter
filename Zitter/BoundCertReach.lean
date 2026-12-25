/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertTest

/-!
# Binding and exclusion can both be decided by a finite witness
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


theorem debye_remainder (hd : 0 < d) (hX : 0 < X)
    (m : 0 < a) (l : 8 * (z * d) ≤ a * X) (i : d * X ≤ r) :
    -debye z d r * r ^ 2 ≤ a / 2 := by
  have hr := (mul_pos hd hX).trans_le i
  have w : (r / d / 2) ^ 2 ≤ exp (r / d) := by
    have b : r / d / 2 ≤ exp (r / d / 2) := by linarith only [add_one_le_exp (r / d / 2)]
    have q := pow_le_pow_left₀ (by positivity) b 2
    rw [sq (exp _),← exp_add,add_halves] at q
    exact q
  have b : 8 * z * d ≤ a * (r / d) :=
    (mul_assoc _ _ _).le.trans (l.trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀' hd).mpr i) m.le))
  have t := (mul_le_mul_of_nonneg_right b (div_pos hr hd).le).trans
    (show a * (r / d) * (r / d) ≤ 4 * a * exp (r / d) by
      linarith only [mul_le_mul_of_nonneg_left w m.le])
  rw [debye,exp_neg]
  field_simp at t ⊢
  linarith only [t]

theorem Envelope.binds (h : Envelope k z d 1 P Q A D H)
    (p : 0 < z) (u : z < 1) (hd : 0 < d) (hk : k ≤ -1 ∨ 1 ≤ k) (hX : 0 < X)
    (i : target k n (d * X) ≤ H X) :
    Binds k n (debye z d) := by
  have v := debye_electric p u hd
  have y := h.compare (v.trial_spec hk le_rfl) p hd (mul_pos hd hX)
  rw [one_mul,mul_div_cancel_left₀ _ hd.ne'] at y
  exact (v.test hk n).mpr ⟨_,mul_pos hd hX,i.trans_lt (sub_pos.mp y)⟩

theorem Envelope.excludes (h : Envelope k z d (-1) P Q A D H)
    (p : 0 < z) (u : z < 1) (hd : 0 < d) (hk : k ≤ -1 ∨ 1 ≤ k) (hX : 0 < X)
    (i : H X ≤ rail a n (d * X)) (l : |a| ≤ d * X)
    (m : 0 < margin k a) (t : 8 * (z * d) ≤ margin k a * X) :
    ¬ Binds k n (debye z d) := by
  have f := (debye_electric p u hd).trial_spec hk le_rfl
  have y := h.compare f p hd (mul_pos hd hX)
  rw [neg_one_mul,neg_pos,mul_div_cancel_left₀ _ hd.ne'] at y
  exact f.excludes (mul_pos hd hX) l m (fun _ hr => debye_remainder hd hX m t hr)
    ((sub_neg.mp y).le.trans i)

end Zitter.BoundElectron.Parity
